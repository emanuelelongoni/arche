---
level: inquiry
unit: index
title: The index
stage: Fourth of five. Of the action, only the number of points is left.
question: What does the index of a subgroup control?
---
A few chairs stand round a table, and on each sits a guest. A group gives orders. Each of its elements says, for every chair, to which chair its guest shall go, and no two guests are sent to the same one. The order of a product is the two orders given one after the other. Two different elements may give the same order. We suppose that a guest on any chair can be sent to any other.

Call one chair the first. The elements that leave its guest seated form a subgroup $H$. Those that send this guest to another given chair are a coset of $H$. So a chair is a coset, and the number of chairs is the index. Suppose that somebody tells you only this number, and perhaps how many elements the group has. What must be true?

::chairs

## Two chairs

@ index-two
If the first guest stays, the second has nowhere to go. So the elements of $H$ are those that move nobody, and we should have found the same subgroup had we called the other chair the first. But for another chair one finds a conjugate $gHg^{-1}$, where $g$ sends the first guest there. So $gHg^{-1} = H$ for every $g$, and $H$ is normal. A subgroup of index two always is, in every group, finite or not.

With three chairs the proof ends. If the first guest stays, the other two can still change places. In $S_3$, which can send three guests about in all six ways, they do.

## Too many elements

@ small-index
At a table with four chairs there are only $4! = 24$ different orders. Let a group of $36$ elements give orders there. Then two of its elements, $g$ and $h$, give the same one, and $g^{-1}h$ moves nobody without being $e$. The elements that move nobody form a normal subgroup. Here it is neither $\lbrace e \rbrace$ nor the whole group, and we found it by comparing two numbers.

An infinite group must have such elements at every table with finitely many chairs.

## Who can change places

@ smallest-prime
Now let a group of $45$ elements give orders at a table with three chairs. Then $H$ has $15$ elements. The first guest stays, two others are left, and all they could do is to change places. If they did, half of the elements of $H$ would do it and half would not, and $15$ has no half. So nobody moves, and $H$ is normal.

The same works for more chairs. Let their number be a prime $p$, and suppose that no smaller prime divides the order of the group. Take a guest on one of the other chairs, and count the chairs that this guest can reach under $H$, the guest's own among them. This number divides the order of $H$, so all its prime factors are at least $p$. But it is at most $p - 1$, for the first chair is taken. So it is $1$: each guest reaches only their own chair, and again nobody moves.

## Two tables

@ multiply-and-meet
The same group gives orders at two tables. Follow one guest at each. How many pairs of places can the two reach?

Let the integers give the orders, so that $k$ sends every guest $k$ chairs further round, and let the tables have four chairs and six. Two guests who begin on the chairs with the number $0$ are always both on even chairs or both on odd ones. So they reach at most $12$ of the $24$ pairs. And they do reach $12$, for they are both back at $0$ for the first time after $12$ steps.

If the numbers of chairs, $m$ and $n$, have no common divisor except $1$, this cannot happen. Each chair of the first table occurs in equally many of the pairs, so the number of pairs is a multiple of $m$. In the same way it is a multiple of $n$. So it is $mn$, and every pair occurs.

## A part of the group

@ double-cosets
Let only the elements of a subgroup $K$ give orders. Then some chairs may no longer be reached from others, and the chairs fall into parts. They need not be equally large. When $S_3$ sends three guests about and only $H$ is left to speak, the first chair is a part by itself, and the other two are the second part.

## What the number does not say

There are three chairs and six elements. The group may be $S_3$, and all six orders are given. Or it is cyclic, the guests are only sent round, and each order is given by two elements. In the first case $H$ is not normal, in the second it is. The two numbers are the same.

## Around it

- **Before it.** The chairs with their guests are the action on cosets. `coset-actions`
- **Beside it.** A larger field has a degree over a smaller one, and two degrees without a common divisor multiply as the two tables do. `fields`
- **After it.** A normal subgroup lets one take a group apart. `quotient-group`
- **Further up.** A simple group has no normal subgroup to spare. So at every table where it moves anybody, there must be room for all its elements. `simple`
