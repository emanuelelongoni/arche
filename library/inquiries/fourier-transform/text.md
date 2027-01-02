title: Distances without names
question: What becomes of the waves on the whole line?
design: fourier-transform
needs: complex numbers of absolute value one, integrals, limits
colour: #6c2f8a
form: chapters

# Distances without names
@ Does a ruler know where its marks are?

A ruler was lost on a beach. The sea has washed its marks away. But there is a note on which somebody had once written down the distance between *any two* of the marks, sorted by size, and without saying which marks they belong to:
$$2,\ 3,\ 5,\ 7,\ 8,\ 10 .$$

*Can you draw the ruler again?*

:::try ruler
Where were the marks? Put the first one at $0$.
+++ A hint
How many marks were there? How far is the last one from the first?
+++ Another hint
One pair has the distance $8$. Which pairs can this be?
+++ Ours
Four marks have $6$ distances. The largest one, $10$, belongs to the two ends. So two marks are at $0$ and $10$. The distance $8$ must belong to one of the ends: if two marks between the ends were $8$ apart, the first of them would be nearer than $2$ to the mark at $0$, and there is no distance below $2$. So there is a mark at $2$ or at $8$. These two cases are mirror images. Take $2$. Now the distances $2$, $8$, $10$ are used up, and $3$, $5$, $7$ are left. They are the distances of the last mark $y$ from $0$, from $10$ and from $2$. The first two add up to $10$, so they are $3$ and $7$, and the third one is $5$. So $y = 7$. So the marks were at $0, 2, 7, 10$, or the other way round.
:::

Left and right can't be told from distances. This is no surprise. But apart from that, does such a list always tell where the marks were?

:::piece rulers
:::

*Here are two rulers. Press the numbers to put marks on them or to take them away.* Both show their distances. At the beginning they carry marks at $0, 1, 4, 10, 12, 17$ and at $0, 1, 8, 11, 13, 17$.

:::try twins
Compare the two lists of distances, and the two rulers. What do you notice?
+++ Ours
Both lists are $1, 2, 3, \dots, 13$ and $16$, $17$, each of them once. But the rulers are not the same, and neither is the mirror image of the other: turned round the first one has its marks at $0, 5, 7, 13, 16, 17$. So whoever knows all distances need not know the ruler.
:::

How can that be? We could look for more pairs by trial. But there is a way to understand it. It consists in letting the ruler *sound*.

For each mark $a$ and each real number $\xi$ take the number $e^{-2\pi ia\xi}$. It lies on the circle with the radius $1$. If $\xi$ grows, it runs round the circle, and the faster, the further the mark is from $0$. Add up these numbers for all marks of the ruler $A$:
$$F_A(\xi) = \sum_{a\in A}e^{-2\pi ia\xi} .$$
On a circle only waves with whole frequencies fit. On a line nothing has to fit, and so $\xi$ may be *any* real number.

:::try strength
Show that the *strength* $|F_A(\xi)|^2$ can be calculated from the list of distances alone. What happens to $F_A$ if the ruler is moved along by $s$?
+++ A hint
For a complex number, $|w|^2 = w\,\overline w$. Multiply out.
+++ Ours
We get a sum over all pairs of marks, $|F_A(\xi)|^2 = \sum_{a, b}e^{-2\pi i(a - b)\xi}$. The $n$ pairs with $a = b$ give $n$. Two different marks with the distance $d$ occur in both orders and give $e^{2\pi id\xi} + e^{-2\pi id\xi} = 2\cos2\pi d\xi$. So
$$|F_A(\xi)|^2 = n + \sum_d2\cos2\pi d\xi ,$$
where $d$ runs through the list of distances.

If the ruler is moved by $s$, each term gets the factor $e^{-2\pi is\xi}$. This has the absolute value $1$. So $F_A$ changes, but the strength does not.
:::

Distances know the strengths of the waves and not their *positions on the circle*. Now it is easy to make twins.

:::try sumdiff
Let $U$ and $V$ be two sets of numbers. Make a ruler from all sums $u + v$ and another one from all differences $u - v$. Suppose that no mark occurs twice. Why do both have the same distances? Try $U = \{6, 7, 9\}$ and $V = \{-6, 2, 6\}$.
+++ A hint
What is $F$ for the ruler of all sums?
+++ Another hint
If all marks change their sign, $F$ becomes its mirror image $\overline F$ in the plane of complex numbers.
+++ Ours
Since $e^{-2\pi i(u+v)\xi} = e^{-2\pi iu\xi}e^{-2\pi iv\xi}$, the sum over all pairs is a product: the ruler of sums has $F_UF_V$. The ruler of differences has $F_U\overline{F_V}$. Both have the strength $|F_U|^2|F_V|^2$.

Distances can be counted by hand, too. The distances among the sums come from $(u - u') + (v - v')$ and those among the differences from $(u - u') - (v - v')$. If one exchanges the names $v$ and $v'$, one turns into the other.

In the example the sums are $0, 1, 3, 8, 9, 11, 12, 13, 15$ and the differences are $0, 1, 3, 4, 5, 7, 12, 13, 15$. These are two different rulers with nine marks and the same $36$ distances.
:::

And do the strengths tell the distances? Yes, if one listens long enough.

:::try listen
Let $d, d' > 0$. What is the mean of $2\cos(2\pi d\xi)\cos(2\pi d'\xi)$ over a very long interval $0 \le \xi \le X$? How does one get from the strengths of a ruler to its list of distances?
+++ A hint
$2\cos\alpha\cos\beta = \cos(\alpha + \beta) + \cos(\alpha - \beta)$. What is the mean of $\cos2\pi c\xi$?
+++ Ours
For $c \ne 0$ the integral of $\cos2\pi c\xi$ over $[0, X]$ is at most $\frac1{2\pi|c|}$ in size, so the mean tends to $0$ for $X \to \infty$. So the mean in question tends to $1$ if $d = d'$ and to $0$ if not. Multiply the strength by $\cos2\pi d\xi$ and take the mean over longer and longer intervals. The limit says how often $d$ is in the list.
:::

:::law Distances and strengths
Two finite sets $A$ and $B$ of real numbers have the same list of distances if and only if $|F_A(\xi)| = |F_B(\xi)|$ for all real $\xi$.
:::

:::answer 0
Say it roughly. **What becomes of the waves on the whole line?** What did you do here with waves, and what is different from waves on a ring?
:::

# A hair in the light
@ How does one measure a hair with a torch?

Take a pointer with red laser light, and hold a hair into the beam. On the wall, two metres away, one does not see a shadow. One sees a row of bright and dark spots, at a right angle to the hair, several centimetres wide. *The hair is thinner than a tenth of a millimetre. Why is its trace so large?*

Light is a wave. From each place $x$ in the beam a wave goes on in all directions. Look in the direction that makes the angle $\theta$ with the beam. The waves from the places $0$ and $x$ have ways of different lengths, the difference being $x\sin\theta$. With the wavelength $\lambda$ that is $x\frac{\sin\theta}\lambda$ waves. So the wave from $x$ arrives with the factor $e^{-2\pi ix\xi}$, where $\xi = \frac{\sin\theta}\lambda$. (One can also take the other sign. That reflects the wall.)

If $f(x)$ tells how much light goes through at $x$, all waves together add up to
$$\hat f(\xi) = \int f(x)\,e^{-2\pi ix\xi}\,dx .$$
This is the sum $F_A$ of a ruler with very many very faint marks. It is called the *Fourier transform* of $f$. Each direction has its $\xi$, and what the eye sees there is the strength $|\hat f(\xi)|^2$.

:::piece light
:::

*Make the slit narrower. Then use two slits.*

:::try slit
Light comes through a slit of the width $w$: let $f(x) = 1$ for $|x| \le \frac w2$ and $0$ elsewhere. Calculate $\hat f$. In which directions is it dark?
+++ A hint
What is the integral of $e^{-2\pi ix\xi}$ over $x$?
+++ Ours
For $\xi \ne 0$ it is
$$\hat f(\xi) = \frac{e^{\pi iw\xi} - e^{-\pi iw\xi}}{2\pi i\xi} = \frac{\sin\pi w\xi}{\pi\xi} ,$$
and $\hat f(0) = w$. It is dark for $\xi = \pm\frac1w, \pm\frac2w, \dots$ A narrow slit gives a *wide* picture. If the slit becomes half as wide, the dark places move twice as far apart.
:::

In the directions $\xi = \frac kw$ the slit is a whole number of wavelengths across, as seen from there. To each wave from one place there is another wave that cancels it.

But a hair is no slit. It is the opposite, something that stands in the way.

:::try hair
Let $b(x)$ be the whole beam, without the hair, and $f$ the light that a slit of the size of the hair would let through. What is the transform of the beam with the hair in it? The beam is wide, and without the hair it makes only one small bright spot straight ahead. What does one see beside this spot?
+++ A hint
The integral of a difference is the difference of the integrals.
+++ Ours
With the hair the light is $b - f$, if the beam is equally bright across the hair. Its transform is $\hat b - \hat f$. Away from the middle $\hat b$ is practically $0$. So what is left there is $-\hat f$, with the strength $|\hat f|^2$. Beside the bright spot a hair makes the *same picture as a slit of the same width*.
:::

Jacques Babinet noticed this in the nineteenth century. And with it one can measure a hair.

:::try measure
The light has the wavelength $650$ nanometres, and the wall is $2$ metres away. The dark places lie $1.6$ centimetres apart. How thick is the hair?
+++ A hint
At small angles $\sin\theta$ is nearly the distance on the wall divided by $2$ metres.
+++ Ours
From one dark place to the next $\xi$ grows by $\frac1w$, so $\sin\theta$ grows by $\frac\lambda w$, and the place on the wall moves by $2\,\text m\cdot\frac\lambda w$. So $w = \frac{2\cdot650\cdot10^{-9}}{0.016}$ metres, and this is $0.08$ millimetres. The wall has enlarged the hair two hundred times, without a lens.
:::

The rule behind it holds for every $f$, and there are two more of the same kind. They follow from the integral by a substitution.

:::try rules
Let $f$ have the transform $\hat f$. What is the transform of $f(x - s)$, of $f\left(\frac xr\right)$ with $r > 0$, and of $e^{2\pi icx}f(x)$? What does a shift of the hair change in the picture on the wall? What do two equal slits at a distance $s$ make?
+++ A hint
Substitute so that $f$ has the plain variable in it.
+++ Ours
$f(x - s)$ has the transform $e^{-2\pi is\xi}\hat f(\xi)$. A shift becomes a factor of absolute value $1$, and the eye does not see it. So the picture stays in its place if the hair moves.

$f\left(\frac xr\right)$ has the transform $r\,\hat f(r\xi)$: what is made wider on one side becomes narrower on the other.

$e^{2\pi icx}f(x)$ has the transform $\hat f(\xi - c)$. A factor that runs round the circle becomes a shift.

Two slits at a distance $s$ have $\left(1 + e^{-2\pi is\xi}\right)\hat f(\xi)$, with the strength $4\cos^2(\pi s\xi)\,|\hat f(\xi)|^2$. The picture of one slit is crossed by narrow dark lines, at $\xi = \frac1{2s}, \frac3{2s}, \dots$
:::

With two slits there are places that are dark although each slit alone would light them. Light and light can make darkness, if the waves come at the wrong time. What do a thousand slits do?

:::try disc
There are $N$ equal slits at the places $0, s, 2s, \dots, (N-1)s$. Where is the light brightest? How wide are the bright lines? The music on a compact disc is written in tracks that lie $1.6$ thousandths of a millimetre apart. At which angle does a beam of red light with the wavelength $650$ nanometres come back from it, besides the plain reflection?
+++ A hint
For which $\xi$ do all $N$ waves arrive in step? Between two such places, add up the geometric sum.
+++ Ours
The waves are in step if $s\xi$ is a whole number, so at $\xi = \frac ks$. There the strength is $N^2$ times that of one slit. The geometric sum gives the strength $\left(\frac{\sin\pi Ns\xi}{\sin\pi s\xi}\right)^2$ as a factor, and its first zeros beside $\frac ks$ are at a distance of $\frac1{Ns}$. So with a thousand slits the lines are a thousand times as narrow as their distance, and there is hardly any light between them.

For the disc $\sin\theta = \frac\lambda s = \frac{0.65}{1.6} = 0.41$, so $\theta = 24^\circ$. Each colour has its own angle. That is why a disc shows all colours of the rainbow.
:::


# The lost half
@ Can one see the hair again in its picture?

The wall keeps the strength $|\hat f|^2$. Suppose for a moment that we knew more, namely $\hat f$ itself with its positions on the circle. Would we know $f$?

:::try back
Somebody has the function $F_A(\xi) = \sum_{a\in A}e^{-2\pi ia\xi}$ of a ruler. How can this person find out whether there is a mark at the place $x$?
+++ A hint
Remember the means over long intervals. Which of the terms stands still if one multiplies by $e^{2\pi ix\xi}$?
+++ Ours
In $F_A(\xi)\,e^{2\pi ix\xi} = \sum_ae^{2\pi i(x - a)\xi}$ a term with $a = x$ is always $1$. All others run round the circle, and their means over longer and longer intervals tend to $0$. So the mean tends to $1$ if there is a mark at $x$, and to $0$ if there is none.
:::

So $F_A$ knows the whole ruler. The same is true of functions. To find $f(x)$, one multiplies $\hat f(\xi)$ by $e^{2\pi ix\xi}$ and adds up over all frequencies:
$$f(x) = \int\hat f(\xi)\,e^{2\pi ix\xi}\,d\xi .$$
Look at this formula and at the one that defines $\hat f$. Apart from one sign they are the same. On a ring, a function is made of a *list* of waves. On the line, a function is made of a *function*, and the two can change places.

:::try damp
To see why it is true, listen with fading attention: put the factor $e^{-\pi\varepsilon^2\xi^2}$ into the integral. Use that the bell $e^{-\pi x^2}$ is its own transform and that
$$\int\hat f(\xi)g(\xi)\,d\xi = \int f(y)\hat g(y)\,dy .$$
What comes out instead of $f(x)$? What happens if $\varepsilon$ becomes small?
+++ A hint
Here $g(\xi) = e^{2\pi ix\xi}e^{-\pi\varepsilon^2\xi^2}$. Its transform can be found with the rules for shifted and stretched functions.
+++ Another hint
The bell $e^{-\pi(\varepsilon\xi)^2}$ has the transform $\frac1\varepsilon e^{-\pi(y/\varepsilon)^2}$. The factor $e^{2\pi ix\xi}$ shifts it by $x$.
+++ Ours
$\hat g(y) = \frac1\varepsilon e^{-\pi(y-x)^2/\varepsilon^2}$ is a narrow bell over the place $x$, and the area under it is $1$. So the integral gives a *mean of $f$ near $x$*. The smaller $\varepsilon$, the nearer. If $f$ is continuous and bounded, and if $f$ and $\hat f$ have finite integrals of their absolute values, then the left side tends to $\int\hat f(\xi)e^{2\pi ix\xi}d\xi$ and the right side to $f(x)$.
:::

:::law The way back
Let $f$ be continuous and bounded, and let $\int|f|$ and $\int|\hat f|$ be finite. Then $f(x) = \int\hat f(\xi)\,e^{2\pi ix\xi}\,d\xi$ for all $x$.
:::

For functions that are smooth and fall off fast this is [the inversion formula](A:ana.transform.inversion). The step with the two integrals is an exchange of sums: on both sides stands $\iint f(y)g(\xi)e^{-2\pi iy\xi}\,dy\,d\xi$.

:::read R:dev.ana.transform.inversion.four-times-back | Four times, and you are back
Why the transform, done four times, gives every good function back, and which functions it leaves alone.
:::

So nothing is lost on the way to $\hat f$. But the wall does not show $\hat f$. Each photograph, each eye and each counter of light keeps only the strength, and the position on the circle is gone. That was the trouble with the ruler. Two different rulers can have the same strengths.

Is there a remedy? For the ruler there is a surprisingly easy one.

:::try extra
A ruler is $L$ long. You may add *one more mark*, wherever you like, before its distances are written down without names. Where do you put it, so that the list tells the whole ruler?
+++ A hint
Which distances would you recognise in the list as belonging to the new mark?
+++ Ours
Put it far away, at a distance $M > 2L$ from the beginning of the ruler, beyond its end. The old distances are all at most $L$. The distances from the new mark to the old ones are between $M - L$ and $M$, so they are larger than $L$. In the sorted list there is a gap between the two kinds. From the distances $D > L$ one reads off the marks themselves: they are at $M - D$.
:::

:::piece marker
:::

*Move the additional mark.* Near the ruler its distances mix with the others. Far away they stand apart, and there they make a *picture of the ruler*, turned round.

Dennis Gabor did the same with light in 1948. He did not let the light from an object fall on the film alone. He let a second, plain wave fall on it in addition. For the strength of a sum of waves one has
$$|r + w|^2 = |r|^2 + |w|^2 + r\overline w + \overline rw .$$
If $r$ is a known wave, then the last two terms still contain $w$ itself, with its position on the circle. The film then looks like grey dust. But it contains the whole object, in depth. This is a *hologram*, and for it Gabor received the Nobel Prize in 1971. The mark far away is the source of the plain wave.

:::answer 1
**What becomes of the waves on the whole line?** What does one have to know of all waves, so that the function can be found again? Which part is usually lost?
:::

# All the shadows
@ What can be seen from outside?

A doctor wants to know what is inside a head, without opening it. X-rays go through it along straight lines, and behind it one measures how much has been swallowed on each line. That is a *shadow*. One may take shadows from all sides. Is that enough?

First a game with points. In the plane there are $n$ points, all alike. A shadow in some direction tells on which lines with this direction there are points, and how many on each.

:::try npoints
Show that $n + 1$ shadows, in different directions, determine the $n$ points.
+++ A hint
Suppose that there are two different sets with the same shadows. Take a point that is only in the first.
+++ Another hint
Draw the $n + 1$ lines through this point, one in each of the directions. What does the second set have on each of them?
+++ Ours
Suppose the sets $X$ and $Y$, with $n$ points each, have the same $n + 1$ shadows, and $x$ is in $X$ and not in $Y$. On each of the $n + 1$ lines through $x$ in the given directions there is a point of $X$, so there must be a point of $Y$ on it, too. It is not $x$. Different lines through $x$ have no other common point. So $Y$ has at least $n + 1$ points, and this is a contradiction.
:::

Alfréd Rényi found this little theorem in 1952. Are $n$ shadows also enough?

:::piece shadows
:::

*Turn the light, and compare the shadows of the full points and of the hollow points.*

:::try ngon
For each $n \ge 2$ find two different sets of $n$ points that have $n$ equal shadows.
+++ A hint
How many directions does a regular polygon with $2n$ corners have for its sides?
+++ Ours
Take the corners of a regular polygon with $2n$ sides, and colour them in turn full and hollow. Its sides have $n$ different directions, since opposite sides are parallel. In the direction of a side the corners lie in pairs on parallel lines. The numbers of the two corners on such a line add up to the same value, apart from multiples of $2n$, and for a side this value is *odd*. So one of them is full, and the other one is hollow. In each of these $n$ directions the full points and the hollow points have the same shadow.
:::

So $n$ shadows need not be enough, and for a real head, with infinitely many places, no finite number will be. But *all* shadows suffice, and waves show why.

Let $f(x, y)$ tell how much is swallowed at the place $(x, y)$. The shadow for rays along the $y$-axis is $p(x) = \int f(x, y)\,dy$. Take its transform:
$$\hat p(\xi) = \iint f(x, y)\,e^{-2\pi ix\xi}\,dy\,dx .$$

:::try slice
In the plane one has waves with two frequencies, $\hat f(\xi, \eta) = \iint f(x, y)\,e^{-2\pi i(x\xi + y\eta)}\,dx\,dy$. Which part of $\hat f$ does the transform of the shadow show? What do the other shadows show?
+++ A hint
Compare the two integrals. What is $\eta$ in the first one?
+++ Ours
$\hat p(\xi) = \hat f(\xi, 0)$. One shadow shows $\hat f$ on *one line* through the origin. If one turns the figure, its transform turns with it, since $x\xi + y\eta$ is a scalar product. So the shadow in another direction shows $\hat f$ on another line through the origin, at a right angle to the rays. All shadows together show $\hat f$ on all lines through the origin. That is the whole plane. And $\hat f$ determines $f$.
:::

:::law Figures and their shadows
Let $f$ be a continuous function on the plane that is $0$ outside some disc. If all its shadows are $0$, then $f = 0$. So two such functions with the same shadows in all directions are equal.
:::

Each scan in a hospital rests on this. Johann Radon had proved it in 1917, long before anybody could use it. Allan Cormack and Godfrey Hounsfield received the [Nobel Prize of 1979](https://www.nobelprize.org/prizes/medicine/1979/summary/) for making pictures from shadows.

And what if some directions are missing?

:::try ghost
Three directions are given. Find a finite set of points in the plane, each one with the weight $1$ or $-1$, that casts no shadow at all in these three directions: on each line in one of the directions the weights add up to $0$.
+++ A hint
For one direction two points suffice. How does one make two from it?
+++ Another hint
Take a pattern that is invisible in two directions. Put a second copy beside it, with the opposite sign. Where?
+++ Ours
Let $v_1, v_2, v_3$ be arrows in the three directions. Put $+1$ at $0$ and $-1$ at $v_1$. In the direction of $v_1$ both lie on one line and cancel. Now add the same pattern, moved by $v_2$, with opposite signs. Each of the two copies is invisible in the direction of $v_1$, and in the direction of $v_2$ each point cancels with its copy. Then do the same with $v_3$. One gets the eight points $0, v_1, v_2, v_3, v_1 + v_2, \dots, v_1 + v_2 + v_3$, with $+1$ for an even number of arrows and $-1$ for an odd number. If some of them coincide, one makes an arrow longer.

With waves: this pattern has the transform $(1 - e^{-2\pi iv_1\cdot\xi})(1 - e^{-2\pi iv_2\cdot\xi})(1 - e^{-2\pi iv_3\cdot\xi})$, and each factor makes it $0$ on one line through the origin.
:::

Whoever has only finitely many shadows can't exclude such ghosts. So in practice one takes many shadows, and one assumes that a head contains no pattern of this kind.

# Many voices on one wire
@ How do a hundred talks go through one wire?

Two people speak into the same wire at the same time. At the other end one hears the sum $f + g$. How can one get the two voices apart again?

If the two used different *frequencies*, one could separate them. But all human voices use about the same ones. So one has to move them.

Let $f$ be a voice, as a function of the time $x$. Let $\hat f(\xi) = 0$ for $|\xi| > B$: it contains no frequencies above $B$.

:::try carry
What frequencies does $f(x)\cos2\pi cx$ contain? And if one multiplies the result by $2\cos2\pi cx$ again?
+++ A hint
$\cos2\pi cx = \frac12\left(e^{2\pi icx} + e^{-2\pi icx}\right)$, and a factor $e^{2\pi icx}$ shifts the transform by $c$.
+++ Ours
The transform becomes $\frac12\hat f(\xi - c) + \frac12\hat f(\xi + c)$. So the voice now has its frequencies near $c$ and near $-c$, at a distance of at most $B$.

Multiply again: $2\cos^2\alpha = 1 + \cos2\alpha$, so the result is $f(x) + f(x)\cos4\pi cx$. This is the voice itself, and something with frequencies near $\pm2c$. If $c > B$, everything in the second part has frequencies above $B$. One lets through only frequencies up to $B$ and has the voice back.
:::

So each voice gets its own $c$. On the wire runs the sum $f_1(x)\cos2\pi c_1x + f_2(x)\cos2\pi c_2x + \dots$ At the other end, somebody who wants to hear the second voice multiplies by $2\cos2\pi c_2x$ and keeps what is low. This is what one does when one looks for a station on the radio.

:::piece voices
:::

*Move the two voices apart, and then tune in to one of them.* When they are too near each other, one hears both.

:::try apart
How far apart must $c_1$ and $c_2$ be? A voice on the telephone goes up to $4$ kilohertz. How many voices fit between $60$ and $108$ kilohertz?
+++ A hint
Which frequencies does the voice at $c_1$ occupy?
+++ Ours
The voice at $c$ occupies the frequencies from $c - B$ to $c + B$, and the same with the minus sign. Two voices do not overlap if $|c_1 - c_2| \ge 2B$. With $B = 4$ each voice needs $8$ kilohertz, so $6$ of them fit into the $48$ kilohertz.
:::

That is a waste, since the parts above and below $c$ belong to the same voice. If $f$ has real values, $\hat f(-\xi)$ is the mirror image of $\hat f(\xi)$, so one half tells the other one. Telephone companies used to send only one half, and had *twelve* talks in this range. But there is another trick.

:::try quarter
Two voices $f$ and $g$ are sent at the *same* $c > B$: on the wire there is $f(x)\cos2\pi cx + g(x)\sin2\pi cx$. Can the receiver get them apart?
+++ A hint
Multiply by $2\cos2\pi cx$ or by $2\sin2\pi cx$.
+++ Ours
Multiplying by $2\cos$ gives $f\cdot2\cos^2 + g\cdot2\sin\cos$, that is
$$f(x) + f(x)\cos4\pi cx + g(x)\sin4\pi cx .$$
If only the low frequencies are let through, $f$ alone is left. Multiplying by $2\sin$ gives $g$ in the same way. So two voices fit into the place of one. They are told apart by nothing but the *beat*: one wave comes a quarter of a period after the other one.
:::

Here the position on the circle, which the eye can't see, carries a whole second voice.

Nowadays one sends numbers instead of voices. Let us do so with a wire that lets through only the frequencies from $-\frac12$ to $\frac12$. Each number $c_n$ is sent as a pulse at the time $n$. But pulses on such a wire can't be short. They spread over all times. Don't they run into each other?

:::try pulses
Use the pulse $S(x) = \frac{\sin\pi x}{\pi x}$ with $S(0) = 1$. Show that it contains only frequencies between $-\frac12$ and $\frac12$. Send $f(x) = \sum_nc_nS(x - n)$ with finitely many numbers $c_n$. How does the receiver read them?
+++ A hint
You have met this function as a transform. What is $S$ at the whole numbers?
+++ Ours
A slit of the width $1$ has the transform $S$. Read it backwards: $S(x) = \int_{-1/2}^{1/2}e^{2\pi ix\xi}d\xi$ is made of the waves with frequencies from $-\frac12$ to $\frac12$, all equally strong. And $S(n) = 0$ for each whole number $n \ne 0$. So at the time $n$ all other pulses are just passing through $0$, and $f(n) = c_n$. The pulses overlap everywhere, except when one looks.
:::

Could one send more than one number in each unit of time like this? No. [A signal that is made of these frequencies only is known completely from its values at the whole numbers](A:ana.transform.sampling). So there is no room for anything else.

# Order without repetition
@ Which rows of points give sharp light?

Send light through a row of very many equal narrow slits at the places $x_1, x_2, x_3, \dots$ The strength in the direction $\xi$ depends on
$$m_N(\xi) = \frac1N\sum_{n=1}^Ne^{-2\pi ix_n\xi} .$$
If for large $N$ this does not tend to $0$, there is a *bright spot* at $\xi$. All the other directions are dark in comparison.

:::try regular
At which $\xi$ are there bright spots if $x_n = n$? What happens if one rolls a die for each place to decide whether the next step is $1$ or $2$ long?
+++ A hint
For $x_n = n$ it is a geometric sum. For the die look at how the position on the circle changes from one point to the next.
+++ Ours
For a whole number $\xi$ all terms are $1$. For every other $\xi$ the geometric sum has an absolute value of at most $\frac2{|1 - e^{-2\pi i\xi}|}$, whatever $N$ is, so $m_N(\xi) \to 0$. There are bright spots exactly at the whole numbers.

With the die, each step turns the position on the circle by $-\xi$ or by $-2\xi$, as chance will have it. Unless $\xi$ is a whole number, the positions are soon scattered over the circle, and the mean tends to $0$. At whole numbers $\xi$ all steps lead round the circle completely. So there are bright spots only there, and between them a faint glow.
:::

:::read R:dev.ana.transform.poisson.almost-ten | Almost ten
A sum over the whole numbers, and the same sum on the other side. It explains why $135$ digits after the point are $0$.
:::

In a real metal the atoms are not at rest. Does the trembling wash the spots away?

:::try tremble
Each point of the row $x_n = n$ is moved by a chance amount between $-\delta$ and $\delta$, all amounts being equally likely and independent of each other. What happens to the bright spots?
+++ A hint
At a whole number $\xi$ only the chance amounts are left in the sum. What is their mean wave?
+++ Ours
At a whole number $\xi = k$ the term is $e^{-2\pi ik\varrho_n}$ with the chance amount $\varrho_n$. The mean over many points tends to the mean over all $\varrho$ between $-\delta$ and $\delta$, which is $S(2\delta k)$. So the spots stay *where they are* and *as sharp as they are*. They only become weaker, those far out more than the others. The light that is missing in them is spread faintly over all directions.
:::

Crystals are regular in three directions. Their bright spots, seen with X-rays, have been the proof of it since 1912. So for seventy years everybody took sharp spots as a sign of *repetition*. Now look at this row. Its steps have two lengths,
$$S = 1 \quad\text{and}\quad L = 1 + \alpha = 1.618\dots,\qquad \alpha = \frac{\sqrt5 - 1}2 ,$$
and its places are $x_n = n + \alpha\lfloor n\alpha\rfloor$. Here $\lfloor t\rfloor$ is the largest whole number that is not larger than $t$. The steps are $S\,L\,S\,L\,L\,S\,L\,S\,L\,L\,S\,L\,L\dots$

:::try norep
Show that the order of the steps never repeats itself periodically, not even from some place on.
+++ A hint
How large is the share of long steps among the first $N$? What would it be if the row were periodic?
+++ Ours
The step from $x_n$ to $x_{n+1}$ is long if $\lfloor n\alpha\rfloor$ grows by $1$, and short if it stays the same. Among the first $N$ steps after $n = 0$ there are $\lfloor N\alpha\rfloor$ long ones. So their share tends to $\alpha$. In a row that repeats after $p$ steps, from some place on, with $q$ long ones among them, the share would tend to $\frac qp$. But $\alpha$ is irrational.
:::

:::piece chain
:::

*Look at the light from the three rows.* Take more slits, and the bright places become sharper.

So there is a row without repetition that makes light as sharp as a crystal does. Here one can calculate everything.

:::try golden
Write $\{t\} = t - \lfloor t\rfloor$. Show that $x_n = n(1 + \alpha^2) - \alpha\{n\alpha\}$. Then take $\xi = \frac{a + b\alpha}{1 + \alpha^2}$ with whole numbers $a$ and $b$. What does $m_N(\xi)$ tend to?
+++ A hint
What is left of $e^{-2\pi ix_n\xi}$ if one leaves out whole turns?
+++ Another hint
[The numbers $\{n\alpha\}$ are spread evenly over the interval from $0$ to $1$](A:nt.approx.equidistribution). So a mean over them is an integral.
+++ Ours
The first claim follows from $\lfloor n\alpha\rfloor = n\alpha - \{n\alpha\}$. For this $\xi$ we have $x_n\xi = na + nb\alpha - \alpha\xi\{n\alpha\}$. Here $na$ is whole, and $nb\alpha$ differs from $b\{n\alpha\}$ by a whole number. So
$$e^{-2\pi ix_n\xi} = e^{2\pi i(\alpha\xi - b)\{n\alpha\}} .$$
The mean over all $n$ tends to $\int_0^1e^{2\pi i(\alpha\xi - b)t}dt$. That is the wave sum of a slit of width $1$! Its absolute value is $|S(\alpha\xi - b)|$ with the function $S$ of the pulses.
:::

If one puts in $\xi$, then $\alpha\xi - b = \frac{a\alpha - b}{1 + \alpha^2}$. So a spot is bright if $\frac ba$ is a good approximation of $\alpha$. The best ones are quotients of neighbouring Fibonacci numbers, $\frac11, \frac12, \frac23, \frac35, \dots$ They give spots at $1.17$, $1.89$, $3.07$, $4.96$, and so on. Each is $1.618$ times as far out as the one before. If $b = 2a$, then $\frac{a\alpha - b}{1 + \alpha^2} = -a$, since $\alpha^2 = 1 - \alpha$. So these spots go out, except the one in the middle.

:::law The golden row
For $x_n = n + \alpha\lfloor n\alpha\rfloor$ with $\alpha = \frac{\sqrt5-1}2$ there is a bright spot at $\xi = \frac{a + b\alpha}{1 + \alpha^2}$, for whole $a$ and $b$, and its strength is $S\left(\frac{a\alpha - b}{1 + \alpha^2}\right)^2$. Only for $b = 2a \ne 0$ this is $0$, and the spot is missing. At all other $\xi$ the mean $m_N(\xi)$ tends to $0$.
:::

Where does the order come from? From a shadow. Put $m = \lfloor n\alpha\rfloor$. Then $x_n = n + \alpha m$. The points $(n, m)$ lie on the squared paper, just below the line $m = \alpha n$, and the sum $n + \alpha m$ tells how far along this line they are. So the row is the shadow of a strip of squared paper on a slanting line. The paper repeats itself, and the shadow remembers it.

In April 1982 Dan Shechtman saw sharp spots in a metal, in an arrangement with *ten* directions, which no crystal can have. Nobody wanted to believe it, and [the paper appeared two years later](https://en.wikipedia.org/wiki/Quasicrystal). In 2011 he received the Nobel Prize. Such metals are shadows of this kind, of a lattice in six dimensions.

:::answer 2
**What becomes of the waves on the whole line?** You have used waves for hairs, heads, voices and metals. What did all this have in common? Which question did the waves answer each time?
:::

# Nothing ends twice
@ What is impossible on both sides?

A tone is switched on and, after a minute, off again. A wire lets through frequencies up to some bound and no others. Both sound harmless. But a signal can't have both, an end in time and an end in frequency.

:::try twoends
Let $f$ be continuous, $0$ outside the interval from $0$ to $\frac12$, and let $\hat f(\xi) = 0$ for all $|\xi| > B$. Show that $f = 0$.
+++ A hint
Look at $f$ on the interval from $0$ to $1$ and continue it with the period $1$. What are its waves on the ring?
+++ Another hint
On the ring only whole frequencies occur, and the strengths are $\hat f(k)$. How many of them are not $0$?
+++ Ours
Continued with the period $1$, $f$ becomes a continuous function on the ring. The share of the wave $e^{2\pi ikx}$ in it is $\int_0^1f(x)e^{-2\pi ikx}dx = \hat f(k)$, and this is $0$ for $|k| > B$. So only finitely many shares are not $0$. [A continuous function on the ring is determined by its shares](A:ana.fourier.unique), so on the interval from $0$ to $1$ we have
$$f(x) = \sum_{|k| \le B}\hat f(k)\,z^k ,\qquad z = e^{2\pi ix} .$$
Multiplied by a power of $z$ this is a polynomial in $z$. It is $0$ for all $x$ between $\frac12$ and $1$, so it has infinitely many zeros. So all its coefficients are $0$, and $f = 0$.
:::

By the rule for $f\left(\frac xr\right)$ and the rule for shifts the same holds for any bounded interval.

:::law Nothing ends twice
Let $f$ be continuous and $0$ outside a bounded interval, and let $\hat f$ be $0$ outside a bounded interval. Then $f = 0$.
:::

In this sense nobody has ever heard a pure tone. A tone that begins and ends contains frequencies as high as one likes, though most of them are very weak.

An engineer wishes for a perfect filter. It shall let through all frequencies up to $\frac12$ unchanged and nothing else. We know such a thing already from the chapter on voices.

:::try filter
A filter of this kind gets a *click*: a signal so short that it contains all frequencies equally, all in step at the time $0$. What comes out? Why can nobody build this filter as a machine that works while the signal comes in?
+++ A hint
Which sum of waves comes out?
+++ Ours
What comes out is made of all waves with frequencies from $-\frac12$ to $\frac12$, equally strong and in step at the time $0$. That is $S(x) = \frac{\sin\pi x}{\pi x}$. This function is not $0$ for negative $x$. The filter would have to answer *before the click has come*. A recording can be treated like this, since there the future is already known. But a machine that runs along with the signal can only come near to it, and it must deliver the result later.
:::

Not every function of the frequencies is allowed either. If $\int|f|$ is finite, then [$\hat f$ is continuous and tends to $0$ at infinity](A:ana.transform.integrable). One could hope that all continuous functions that tend to $0$ are transforms of such an $f$. [They are not](A:ana.transform.false-onto). Nobody has a simple description of those that are.

What stays the same on both sides is the sum of all strengths. For functions that are smooth and fall off fast we have [$\int|f(x)|^2dx = \int|\hat f(\xi)|^2d\xi$](A:ana.transform.plancherel). Whatever light the hair takes from the beam, one finds it on the wall.

# Your turn
@ What does the other side of it look like?

Four problems. In each of them it pays to change to the other side, from places to frequencies or back.

:::try eight
**Too good to be true.** With $S(x) = \frac{\sin\pi x}{\pi x}$ and $S(0) = 1$ one finds
$$\int S(x)\,dx = 1,\qquad \int S(x)\,S\left(\tfrac x3\right)dx = 1,\qquad \int S(x)\,S\left(\tfrac x3\right)S\left(\tfrac x5\right)dx = 1 ,$$
over the whole line, the first one as a limit of the integrals from $-R$ to $R$. It goes on like this with $\frac x7$, $\frac x9$, $\frac x{11}$ and $\frac x{13}$. With $\frac x{15}$ in addition, a computer says $0.99999999998529\dots$ Is the computer wrong?
+++ A hint
$S\left(\frac xm\right)$ is the mean of $e^{2\pi ix\xi}$ over all $\xi$ with $|\xi| \le \frac1{2m}$. What is a product of such means?
+++ Another hint
Throw a dart at each of the intervals $|\xi| \le \frac1{2m}$ for $m = 3, 5, \dots$ and add up the results to $T$. The product $S\left(\frac x3\right)S\left(\frac x5\right)\cdots$ is the mean of $e^{2\pi ixT}$. Now compare $T$ with the slit $|\xi| \le \frac12$.
+++ Ours
The product of the factors with $m = 3, 5, \dots$ is the mean of $e^{2\pi ixT}$, where $T$ is the sum of the throws. And $\int S(x)e^{2\pi ixT}dx$ is the way back from $S$ to the slit: it is $1$ if $|T| < \frac12$ and $0$ if $|T| > \frac12$. So the whole integral is the *probability that $|T| < \frac12$*.

The sum $T$ is at most $\frac12\left(\frac13 + \frac15 + \dots\right)$. Up to $\frac1{13}$ the bracket is $0.955$. So $|T| < \frac12$ is certain, and the integral is exactly $1$. With $\frac1{15}$ the bracket is $1.022$. Now $|T| > \frac12$ is possible, if all seven darts land very near the same edge. The probability of this is about $1.5\cdot10^{-11}$. The computer is right. David and Jonathan Borwein published these integrals in [2001](https://en.wikipedia.org/wiki/Borwein_integral).
:::

:::piece darts
:::

*Add the throws one after the other.* The picture shows how $T$ is spread. The slit is marked.

:::try antennas
**Four antennas.** The strength of a radio source in the sky can be measured with pairs of antennas on a line, and each pair gives something new only if its distance is new. With four antennas at $0, 1, 4, 6$ one has *every* distance from $1$ to $6$ exactly once. Find out whether five antennas can have every distance from $1$ to $10$ exactly once.
+++ A hint
What would the strength $|F_A(\xi)|^2$ be for such a ruler? Can it be negative?
+++ Another hint
$1 + 2\cos2\pi\xi + 2\cos4\pi\xi + \dots + 2\cos2\pi L\xi = \frac{\sin(2L+1)\pi\xi}{\sin\pi\xi}$. Choose $\xi$ so that the numerator is $-1$.
+++ Ours
For five such marks the strength would be
$$5 + \sum_{d=1}^{10}2\cos2\pi d\xi = 4 + \frac{\sin21\pi\xi}{\sin\pi\xi} .$$
At $\xi = \frac3{42}$ the numerator is $\sin\frac{3\pi}2 = -1$, and $\sin\frac\pi{14} = 0.2225$. So the strength would be $4 - 4.49 < 0$. But $|F_A|^2$ can't be negative. So there is no such ruler. In the same way one sees that it is impossible for every larger number of antennas.
:::

:::try reverse
**The record backwards.** Somebody plays a piece of music, as a function $f$ with real values, backwards. How do the strengths $|\hat f(\xi)|^2$ change? What does this say about the ear? And if somebody takes from a speech all strengths and replaces all positions on the circle by others?
+++ A hint
What is the transform of $f(-x)$?
+++ Ours
$f(-x)$ has the transform $\hat f(-\xi)$, and for real $f$ this is the mirror image $\overline{\hat f(\xi)}$. So *all strengths are the same*. But a word spoken backwards is not understood. So the order of the sounds lies in the positions on the circle. If one changes these at will, the strengths alone say that the speech contained certain frequencies, and no longer when. Yet for a short piece of a sustained vowel the strengths are nearly all that the ear uses. It works on one short piece after the other.
:::

:::try spectrum
**Two houses, one tune.** On the interval from $0$ to $1$ the waves $e^{2\pi ikx}$ with whole $k$ are perpendicular: for $k \ne l$ we have $\int_0^1e^{2\pi i(k - l)x}dx = 0$. Now take the set $\Omega$ that consists of the two intervals from $0$ to $1$ and from $2$ to $3$. Find a set of frequencies, with two in each unit of length, whose waves are perpendicular on $\Omega$. Can copies of $\Omega$ cover the line without overlap?
+++ A hint
For which $\xi$ is the transform of $\Omega$ equal to $0$? It is two slits at the distance $2$.
+++ Ours
The transform of $\Omega$ has the strength $4\cos^2(2\pi\xi)\,S(\xi)^2$. It is $0$ at the whole numbers except $0$, and where $\cos2\pi\xi = 0$, at $\frac14 + \frac k2$ for whole $k$. Take all whole numbers $k$ and all numbers $k + \frac14$. Their differences are whole or of the form $k \pm\frac14$, and apart from $0$ the transform vanishes at all of these. So all these waves are perpendicular on $\Omega$.

And $\Omega$ also fits without gaps: put a second copy at a distance of $1$. The two fill the interval from $0$ to $4$, and then one repeats this.
:::

## Still open

**Tunes and tiles.** In the last problem the set $\Omega$ has enough perpendicular waves to build all functions on it, and its copies fill the line. Bent Fuglede asked in 1974 whether these two things always go together. In spaces of dimension three and more counterexamples have been known since the work of Terence Tao in 2003 and of others soon after. In July 2026 [a preprint](https://arxiv.org/abs/2607.15632) gave two sets of squares in the *plane* that refute both directions. On the line, where the question is easiest to state, [it is open](https://mathworld.wolfram.com/FugledesConjecture.html).

**How many twins?** In December 2026 [a fast method](https://mathworld.wolfram.com/TurnpikeProblem.html) was announced that finds all rulers with a given list of whole distances, with a proof checked by a computer. But how many different rulers with $n$ marks can share one list? Sums and differences of more and more sets, in place of $U$ and $V$, give as many as one likes if $n$ grows. Paul Lemke, Steven Skiena and Warren Smith [proved bounds](https://archive.dimacs.rutgers.edu/archive/TechnicalReports/abstracts/2002/2002-37.html) for the largest number. We know of no exact answer.

:::answer 3
**What becomes of the waves on the whole line?** Answer for the last time. What plays the part of the list of waves? What can one see from the other side, and what gets lost if only the strengths are kept?
:::

:::ours
**Our answer.** On a ring only waves with whole frequencies fit, and a function becomes a list. On the line every real number is a frequency, and a function becomes another *function*, $\hat f(\xi) = \int f(x)e^{-2\pi ix\xi}dx$. The way back is the same integral with the other sign, if both functions are good enough. So neither side is the original. They are two views of one thing.

What is hard to see on one side is often plain on the other. A shift becomes a factor, wide becomes narrow, and putting one pattern at all places of another becomes a product. So one finds the width of a hair on a wall, a head in its shadows, and a hundred voices on a wire. Sharp spots do not even need a pattern that repeats itself. The shadow of a regular pattern is enough.

But each complex number $\hat f(\xi)$ has a strength and a position on its circle, and light shows only the strength. The strengths know the distances and no more. So two rulers can look the same. A second wave that one knows brings the lost half back.

And nothing, apart from $0$, ends on both sides.
:::

:::found
- Two rulers with the same distances, and the product that makes such twins
- A hair that makes the same picture as a slit
- One more mark, far away, that turns a list of distances into a picture
- Points that are determined by one shadow more than their number, and ghosts without shadows
- Two voices on one frequency, a quarter of a beat apart
- A row that never repeats itself and still gives sharp light
- A filter that would have to answer before it is asked, and an integral that is a game of darts
:::
