---
level: inquiry
unit: coset-actions
title: Coset actions
stage: Second of five. The points have lost their names, and only their movement is left.
question: What does a group look like through its action on the cosets of a subgroup?
---
Three cups stand in a row, upside down, and under one of them is a ball. Somebody exchanges the cups, left with middle or middle with right, as often as they like. You watch only the ball. What do you learn about what they did?

However many exchanges there are, only six things can come of them, for three cups can be put into three places in six ways. We call these six the *moves*. Two sequences of exchanges that bring every cup to the same place count as one move, and all moves together are the group $S_3$.

::cups

## The ball

@ every-transitive-action
Let the ball begin on the left. In the end it is on the left, in the middle or on the right, and for each of these places there are two moves that bring it there. The two that bring it back to the left form a subgroup $H$. The two that bring it to the middle are a coset of $H$, and so are the two that bring it to the right. So what you see is never a move. You see a coset.

It is no different with other things that one might watch. If the moves can bring the thing from each of its states to each other, then its states are the cosets of a subgroup, namely of the moves that bring it back to where it began.

## Another place to begin

@ conjugate-subgroups
A friend watches the same game, but there the ball began in the middle. The moves that bring that ball back are not the two of $H$. Still, one knows them at once. Take a move $g$ that carries the left place to the middle: go back by $g^{-1}$, make one of the moves of $H$, and return by $g$. So they form the subgroup $gHg^{-1}$, a *conjugate* of $H$. The three places give three subgroups and one game.

We call two games the same if the states of the one can be given the names of the states of the other, so that every move does the same in both. Conjugate subgroups then give the same game, begun at different states. And no others do: if two games are the same, two states with one name are left alone by the same moves, so the subgroup of the one is found among those of the other, and those are conjugate. For three cups this leaves four games in which every state can be reached from every other. They have six states, three, two, and one.

## What a watcher forgets

@ kernel
Somebody else does not look at the cups. They count the exchanges, and remember only whether the number is even or odd. This is the game with two states. Three of the six moves do nothing to it: to leave all cups where they are, and to send all three round, one way or the other. These moves are *forgotten*.

Is anything forgotten by those who watch the ball? A single ball does hide a lot. But let the game be repeated with the ball beginning at each of the three places, and with the same move each time. Only the move that does nothing brings it back all three times. So three states are enough to tell six moves apart. What a game forgets are the moves that lie in $H$ and in all its conjugates.

## Who can tell whom

@ maps
A third person has painted the cups red, white and green, and sees everything: six arrangements, one for each move. If the ball is under the red cup, this person can always say where it is, and can also say whether the number of exchanges was even.

Can you, who see only the ball, tell the one who counts whether the number is even? You see the ball on the left. Exchange the other two cups. For you nothing has changed, and the answer has. So you cannot. This is strange at first, since your game forgets no move and that other game forgets half of them. But to tell the moves apart, one place to begin with is not enough. One needs two, and at any moment you see only one.

The test is always the same. Take what the first watcher sees, and look at the moves that leave it as it is. If one of them changes what the other sees, the first cannot know it. If none does, the first can work it out.

## Moving and painting

@ translations
The painted cups can be changed in two ways. One can exchange places, whatever stands there. Or one can exchange colours, so that red becomes white and white becomes red, wherever they are. Do the one and then the other, and it does not matter which came first. There are six ways to change the colours. No other rule that turns arrangements into arrangements agrees with every move in this way. For if one knows what it does to a single arrangement, the moves carry this to all the others, and for a single arrangement there are only six possibilities.

With the ball alone there is no such rule, except to change nothing. A rule that names another cup than the one with the ball, even for a single place of the ball, would have to prefer one of the two others, and there is a move that keeps the ball and exchanges them.

## Two balls

@ pieces
Now put in two balls, a black one and a white one. Each may be under any cup, and both may be under the same. There are nine states. But no move parts two balls that are under one cup, or brings together two that are not. So this is not one game but two, side by side: three states with the balls together, and that is the game with one ball, and six with the balls apart, and that is the game with the painted cups.

Whatever one watches falls into such pieces, and each piece is again a game of cosets. For three cups there are only four kinds to choose from.

## Around it

- **Before it.** Why does each place come from equally many moves? `fibres`
- **Beside it.** A field with its symmetries is watched in the same way. What stays fixed under a subgroup is a field between the two. `galois`
- **After it.** Forget the moves and keep only the number of states. `index`
- **Further up.** Loops in a space carry the sheets that lie above a point to one another. This is such a game, too. `coverings`
