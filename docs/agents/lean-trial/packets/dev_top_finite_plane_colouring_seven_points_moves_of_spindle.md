ENTRY library/drills/dev.top.finite.plane-colouring.seven-points.yaml#dev.top.finite.plane-colouring.seven-points/moves-of-spindle
Kind: drill

Options and blanks are numbered from 0; `answer` is the key; `notes` are hints shown with an option.

id: dev.top.finite.plane-colouring.seven-points/moves-of-spindle
form: numbers
question: In the figure of seven points the two pairs of triangles have the long diagonals $AD$ and $AD'$, both
  of length $\sqrt3$.
rows:
- How many pairs of points have the distance $1$?
- With four colours, how many colours must at least occur among the seven points in a correct colouring?
answer:
- '11'
- '4'
explanation: 'Each pair of triangles has five sides, and there is the segment $DD''$. There are no others. Only
  $B$ and $C$ have the distance $1$ from both $A$ and $D$, so $D$ does not have it from $B''$ or $C''$, and in the
  same way $D''$ does not have it from $B$ or $C$. The second pair is turned by an angle $\theta$ between $0^\circ$
  and $60^\circ$. So from $A$ one sees $B$ or $C$ and $B''$ or $C''$ at the angle $\theta$, $60^\circ - \theta$
  or $60^\circ + \theta$, and never at $60^\circ$. With three colours $D$ and $D''$ would both have the colour of
  $A$. So a correct colouring needs a fourth. Four are enough: one for $A$ and $D$, one for $B$ and $B''$, one for
  $C$ and $C''$, and one for $D''$.'
