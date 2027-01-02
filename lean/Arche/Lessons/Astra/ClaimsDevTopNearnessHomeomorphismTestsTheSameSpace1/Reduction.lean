import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Display
import Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Smooth
noncomputable section
namespace Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Reduction
open Shared
open scoped unitInterval

open Display
inductive Kind where
  | blank | rod | two | three | ring | apart | fork | tail | tree | cycle | eight
  deriving DecidableEq, Fintype

/-- An isolated circle has one loop with an arbitrary basepoint.
Two arms with the same ends are distinct edges. -/
def model : Kind → Graph
  | .blank => []
  | .rod => [(0,1)]
  | .two => [(0,1),(2,3)]
  | .three => [(0,1),(2,3),(4,5)]
  | .ring => [(0,0)]
  | .apart => [(0,1),(2,2)]
  | .fork => [(0,1),(0,2),(0,3)]
  | .tail => [(0,0),(0,1)]
  | .tree => [(0,1),(0,2),(0,3),(1,4),(1,5)]
  | .cycle => [(0,1),(0,1),(0,2),(1,3)]
  | .eight => [(0,1),(0,1),(0,1)]

/-- A certificate of graph smoothing. Each step may permute or reverse edges
and rename vertices, preserving precisely the endpoint equalities. Suppress
a vertex only when the first two edges are its entire incidence list. -/
inductive Reduces : Graph → Graph → Type where
  | done {G H} (p) (h : Smooth.valid G H p = true) : Reduces G H
  | step {G H r v s T} (p) (h : Smooth.valid G ((r,v)::(v,s)::T) p = true)
      (c : Smooth.can r v s T = true) (tail : Reduces ((r,s)::T) H) : Reduces G H

def realize {X : Type} [TopologicalSpace X] {G H : Graph}
    (a : Atlas X G) : Reduces G H → Atlas X H
  | .done p h => Smooth.permute a p h
  | .step p h c t => realize (Smooth.merge (Smooth.permute a p h) c) t

def kind (m : Mask) : Kind :=
  match m.val with
  | 0 => .blank
  | 1 => .rod
  | 2 => .rod
  | 3 => .rod
  | 4 => .rod
  | 5 => .two
  | 6 => .rod
  | 7 => .rod
  | 8 => .rod
  | 9 => .two
  | 10 => .two
  | 11 => .two
  | 12 => .rod
  | 13 => .two
  | 14 => .rod
  | 15 => .rod
  | 16 => .rod
  | 17 => .two
  | 18 => .two
  | 19 => .two
  | 20 => .two
  | 21 => .three
  | 22 => .two
  | 23 => .two
  | 24 => .rod
  | 25 => .two
  | 26 => .two
  | 27 => .two
  | 28 => .rod
  | 29 => .two
  | 30 => .rod
  | 31 => .rod
  | 32 => .rod
  | 33 => .rod
  | 34 => .two
  | 35 => .rod
  | 36 => .two
  | 37 => .two
  | 38 => .two
  | 39 => .rod
  | 40 => .two
  | 41 => .two
  | 42 => .three
  | 43 => .two
  | 44 => .two
  | 45 => .two
  | 46 => .two
  | 47 => .rod
  | 48 => .rod
  | 49 => .rod
  | 50 => .two
  | 51 => .rod
  | 52 => .two
  | 53 => .two
  | 54 => .two
  | 55 => .rod
  | 56 => .rod
  | 57 => .rod
  | 58 => .two
  | 59 => .rod
  | 60 => .rod
  | 61 => .rod
  | 62 => .rod
  | 63 => .ring
  | 64 => .rod
  | 65 => .two
  | 66 => .rod
  | 67 => .rod
  | 68 => .rod
  | 69 => .two
  | 70 => .fork
  | 71 => .fork
  | 72 => .two
  | 73 => .three
  | 74 => .two
  | 75 => .two
  | 76 => .rod
  | 77 => .two
  | 78 => .fork
  | 79 => .fork
  | 80 => .rod
  | 81 => .two
  | 82 => .rod
  | 83 => .rod
  | 84 => .rod
  | 85 => .two
  | 86 => .fork
  | 87 => .fork
  | 88 => .rod
  | 89 => .two
  | 90 => .rod
  | 91 => .rod
  | 92 => .ring
  | 93 => .apart
  | 94 => .tail
  | 95 => .tail
  | 96 => .rod
  | 97 => .rod
  | 98 => .rod
  | 99 => .ring
  | 100 => .rod
  | 101 => .rod
  | 102 => .fork
  | 103 => .tail
  | 104 => .two
  | 105 => .two
  | 106 => .two
  | 107 => .apart
  | 108 => .rod
  | 109 => .rod
  | 110 => .fork
  | 111 => .tail
  | 112 => .fork
  | 113 => .fork
  | 114 => .fork
  | 115 => .tail
  | 116 => .fork
  | 117 => .fork
  | 118 => .tree
  | 119 => .cycle
  | 120 => .fork
  | 121 => .fork
  | 122 => .fork
  | 123 => .tail
  | 124 => .tail
  | 125 => .tail
  | 126 => .cycle
  | _ => .eight

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

/-- The small finite check is data. Lean verifies each permutation, degree
condition and final graph separately by reduction. Mask bit 0 is stroke a. -/
def plan0 : Reduces [] (model .blank) :=
  .done [] (by decide)

def plan1 : Reduces [(0,1)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan2 : Reduces [(1,2)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan3 : Reduces [(0,1),(1,2)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan4 : Reduces [(2,3)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan5 : Reduces [(0,1),(2,3)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan6 : Reduces [(1,2),(2,3)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 3) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan7 : Reduces [(0,1),(1,2),(2,3)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 3) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan8 : Reduces [(3,4)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan9 : Reduces [(0,1),(3,4)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan10 : Reduces [(1,2),(3,4)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan11 : Reduces [(0,1),(1,2),(3,4)] (model .two) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(3,4)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan12 : Reduces [(2,3),(3,4)] (model .rod) :=
  .step (r := 2) (v := 3) (s := 4) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan13 : Reduces [(0,1),(2,3),(3,4)] (model .two) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(0,1)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan14 : Reduces [(1,2),(2,3),(3,4)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(3,4)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 1) (v := 3) (s := 4) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan15 : Reduces [(0,1),(1,2),(2,3),(3,4)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(3,4)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 3) (T := [(3,4)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 0) (v := 3) (s := 4) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan16 : Reduces [(4,5)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan17 : Reduces [(0,1),(4,5)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan18 : Reduces [(1,2),(4,5)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan19 : Reduces [(0,1),(1,2),(4,5)] (model .two) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan20 : Reduces [(2,3),(4,5)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan21 : Reduces [(0,1),(2,3),(4,5)] (model .three) :=
  .done [(0,false),(1,false),(2,false)] (by decide)

def plan22 : Reduces [(1,2),(2,3),(4,5)] (model .two) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan23 : Reduces [(0,1),(1,2),(2,3),(4,5)] (model .two) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(4,5)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 3) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan24 : Reduces [(3,4),(4,5)] (model .rod) :=
  .step (r := 3) (v := 4) (s := 5) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan25 : Reduces [(0,1),(3,4),(4,5)] (model .two) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(0,1)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan26 : Reduces [(1,2),(3,4),(4,5)] (model .two) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(1,2)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan27 : Reduces [(0,1),(1,2),(3,4),(4,5)] (model .two) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(3,4),(4,5)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(0,2)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan28 : Reduces [(2,3),(3,4),(4,5)] (model .rod) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan29 : Reduces [(0,1),(2,3),(3,4),(4,5)] (model .two) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(0,1),(4,5)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(0,1)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan30 : Reduces [(1,2),(2,3),(3,4),(4,5)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(3,4),(4,5)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 1) (v := 3) (s := 4) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 1) (v := 4) (s := 5) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan31 : Reduces [(0,1),(1,2),(2,3),(3,4),(4,5)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(3,4),(4,5)])
    [(0,false),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 3) (T := [(3,4),(4,5)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 0) (v := 3) (s := 4) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 0) (v := 4) (s := 5) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan32 : Reduces [(5,0)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan33 : Reduces [(0,1),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [])
    [(0,true),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan34 : Reduces [(1,2),(5,0)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan35 : Reduces [(0,1),(1,2),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [])
    [(0,true),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan36 : Reduces [(2,3),(5,0)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan37 : Reduces [(0,1),(2,3),(5,0)] (model .two) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan38 : Reduces [(1,2),(2,3),(5,0)] (model .two) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan39 : Reduces [(0,1),(1,2),(2,3),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3)])
    [(0,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 3) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan40 : Reduces [(3,4),(5,0)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan41 : Reduces [(0,1),(3,4),(5,0)] (model .two) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(3,4)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan42 : Reduces [(1,2),(3,4),(5,0)] (model .three) :=
  .done [(0,false),(1,false),(2,false)] (by decide)

def plan43 : Reduces [(0,1),(1,2),(3,4),(5,0)] (model .two) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(3,4)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(3,4)])
    [(0,true),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan44 : Reduces [(2,3),(3,4),(5,0)] (model .two) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan45 : Reduces [(0,1),(2,3),(3,4),(5,0)] (model .two) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(3,4)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 2) (v := 3) (s := 4) (T := [(1,5)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan46 : Reduces [(1,2),(2,3),(3,4),(5,0)] (model .two) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(3,4),(5,0)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 1) (v := 3) (s := 4) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan47 : Reduces [(0,1),(1,2),(2,3),(3,4),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(3,4)])
    [(0,true),(4,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(3,4)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 3) (T := [(3,4)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan48 : Reduces [(4,5),(5,0)] (model .rod) :=
  .step (r := 4) (v := 5) (s := 0) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan49 : Reduces [(0,1),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(4,5)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 4) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan50 : Reduces [(1,2),(4,5),(5,0)] (model .two) :=
  .step (r := 4) (v := 5) (s := 0) (T := [(1,2)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan51 : Reduces [(0,1),(1,2),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(4,5)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(4,5)])
    [(0,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 4) (T := [])
    [(0,true),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan52 : Reduces [(2,3),(4,5),(5,0)] (model .two) :=
  .step (r := 4) (v := 5) (s := 0) (T := [(2,3)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan53 : Reduces [(0,1),(2,3),(4,5),(5,0)] (model .two) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(4,5)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 4) (T := [(2,3)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan54 : Reduces [(1,2),(2,3),(4,5),(5,0)] (model .two) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(4,5),(5,0)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 4) (v := 5) (s := 0) (T := [(1,3)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan55 : Reduces [(0,1),(1,2),(2,3),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(4,5)])
    [(0,true),(4,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(4,5)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 3) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 4) (T := [])
    [(0,true),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan56 : Reduces [(3,4),(4,5),(5,0)] (model .rod) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 0) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan57 : Reduces [(0,1),(3,4),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(3,4),(4,5)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(1,5)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 1) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan58 : Reduces [(1,2),(3,4),(4,5),(5,0)] (model .two) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(1,2),(5,0)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 0) (T := [(1,2)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan59 : Reduces [(0,1),(1,2),(3,4),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(3,4),(4,5)])
    [(0,true),(4,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(3,4),(4,5)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(5,2)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 2) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan60 : Reduces [(2,3),(3,4),(4,5),(5,0)] (model .rod) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(4,5),(5,0)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 0) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan61 : Reduces [(0,1),(2,3),(3,4),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(3,4),(4,5)])
    [(0,true),(4,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 3) (s := 4) (T := [(1,5),(4,5)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(1,5)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 1) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan62 : Reduces [(1,2),(2,3),(3,4),(4,5),(5,0)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 3) (T := [(3,4),(4,5),(5,0)])
    [(0,false),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 1) (v := 3) (s := 4) (T := [(4,5),(5,0)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 1) (v := 4) (s := 5) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 0) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan63 : Reduces [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)] (model .ring) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(3,4),(4,5)])
    [(0,true),(5,true),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(3,4),(4,5)])
    [(0,true),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 3) (T := [(3,4),(4,5)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(4,5)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 4) (s := 5) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))))

def plan64 : Reduces [(5,2)] (model .rod) :=
  .done [(0,false)] (by decide)

def plan65 : Reduces [(0,1),(5,2)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan66 : Reduces [(1,2),(5,2)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 5) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan67 : Reduces [(0,1),(1,2),(5,2)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(5,2)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 5) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan68 : Reduces [(2,3),(5,2)] (model .rod) :=
  .step (r := 3) (v := 2) (s := 5) (T := [])
    [(0,true),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan69 : Reduces [(0,1),(2,3),(5,2)] (model .two) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(0,1)])
    [(1,true),(2,true),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan70 : Reduces [(1,2),(2,3),(5,2)] (model .fork) :=
  .done [(0,true),(1,false),(2,true)] (by decide)

def plan71 : Reduces [(0,1),(1,2),(2,3),(5,2)] (model .fork) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(5,2)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.done [(0,true),(1,false),(2,true)] (by decide))

def plan72 : Reduces [(3,4),(5,2)] (model .two) :=
  .done [(0,false),(1,false)] (by decide)

def plan73 : Reduces [(0,1),(3,4),(5,2)] (model .three) :=
  .done [(0,false),(1,false),(2,false)] (by decide)

def plan74 : Reduces [(1,2),(3,4),(5,2)] (model .two) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(3,4)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan75 : Reduces [(0,1),(1,2),(3,4),(5,2)] (model .two) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(3,4),(5,2)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 5) (T := [(3,4)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan76 : Reduces [(2,3),(3,4),(5,2)] (model .rod) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(3,4)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [])
    [(0,true),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan77 : Reduces [(0,1),(2,3),(3,4),(5,2)] (model .two) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(0,1),(3,4)])
    [(1,true),(3,true),(0,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(0,1)])
    [(0,true),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan78 : Reduces [(1,2),(2,3),(3,4),(5,2)] (model .fork) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(1,2),(5,2)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.done [(0,false),(1,true),(2,true)] (by decide))

def plan79 : Reduces [(0,1),(1,2),(2,3),(3,4),(5,2)] (model .fork) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(3,4),(5,2)])
    [(0,false),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 2) (v := 3) (s := 4) (T := [(0,2),(5,2)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.done [(0,false),(1,true),(2,true)] (by decide)))

def plan80 : Reduces [(4,5),(5,2)] (model .rod) :=
  .step (r := 4) (v := 5) (s := 2) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan81 : Reduces [(0,1),(4,5),(5,2)] (model .two) :=
  .step (r := 4) (v := 5) (s := 2) (T := [(0,1)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan82 : Reduces [(1,2),(4,5),(5,2)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(4,5)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 4) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan83 : Reduces [(0,1),(1,2),(4,5),(5,2)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(4,5),(5,2)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 5) (T := [(4,5)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 0) (v := 5) (s := 4) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan84 : Reduces [(2,3),(4,5),(5,2)] (model .rod) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(4,5)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 4) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan85 : Reduces [(0,1),(2,3),(4,5),(5,2)] (model .two) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(0,1),(4,5)])
    [(1,true),(3,true),(0,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 4) (T := [(0,1)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan86 : Reduces [(1,2),(2,3),(4,5),(5,2)] (model .fork) :=
  .step (r := 4) (v := 5) (s := 2) (T := [(1,2),(2,3)])
    [(2,false),(3,false),(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide))

def plan87 : Reduces [(0,1),(1,2),(2,3),(4,5),(5,2)] (model .fork) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(4,5),(5,2)])
    [(0,false),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 4) (v := 5) (s := 2) (T := [(0,2),(2,3)])
    [(2,false),(3,false),(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide)))

def plan88 : Reduces [(3,4),(4,5),(5,2)] (model .rod) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(5,2)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 2) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan89 : Reduces [(0,1),(3,4),(4,5),(5,2)] (model .two) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(0,1),(5,2)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 2) (T := [(0,1)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan90 : Reduces [(1,2),(3,4),(4,5),(5,2)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(3,4),(4,5)])
    [(0,false),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(1,5)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 1) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan91 : Reduces [(0,1),(1,2),(3,4),(4,5),(5,2)] (model .rod) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(3,4),(4,5),(5,2)])
    [(0,false),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 0) (v := 2) (s := 5) (T := [(3,4),(4,5)])
    [(0,false),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(0,5)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 0) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan92 : Reduces [(2,3),(3,4),(4,5),(5,2)] (model .ring) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(3,4),(4,5)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(4,5)])
    [(0,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 4) (s := 5) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan93 : Reduces [(0,1),(2,3),(3,4),(4,5),(5,2)] (model .apart) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(0,1),(3,4),(4,5)])
    [(1,true),(4,true),(0,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(0,1),(4,5)])
    [(0,true),(2,false),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 4) (s := 5) (T := [(0,1)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(1,false),(0,false)] (by decide))))

def plan94 : Reduces [(1,2),(2,3),(3,4),(4,5),(5,2)] (model .tail) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(1,2),(4,5),(5,2)])
    [(1,false),(2,false),(0,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(1,2),(5,2)])
    [(0,false),(2,false),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 2) (T := [(1,2)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,true)] (by decide))))

def plan95 : Reduces [(0,1),(1,2),(2,3),(3,4),(4,5),(5,2)] (model .tail) :=
  .step (r := 0) (v := 1) (s := 2) (T := [(2,3),(3,4),(4,5),(5,2)])
    [(0,false),(1,false),(2,false),(3,false),(4,false),(5,false)] (by decide) (by decide)
    (.step (r := 2) (v := 3) (s := 4) (T := [(0,2),(4,5),(5,2)])
    [(1,false),(2,false),(0,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(0,2),(5,2)])
    [(0,false),(2,false),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 2) (T := [(0,2)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,true)] (by decide)))))

def plan96 : Reduces [(5,0),(5,2)] (model .rod) :=
  .step (r := 0) (v := 5) (s := 2) (T := [])
    [(0,true),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))

def plan97 : Reduces [(0,1),(5,0),(5,2)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(5,2)])
    [(0,true),(1,true),(2,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 2) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan98 : Reduces [(1,2),(5,0),(5,2)] (model .rod) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(5,0)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 0) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan99 : Reduces [(0,1),(1,2),(5,0),(5,2)] (model .ring) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(5,2)])
    [(0,true),(2,true),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(5,2)])
    [(0,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 5) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan100 : Reduces [(2,3),(5,0),(5,2)] (model .rod) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(5,0)])
    [(0,true),(2,true),(1,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 0) (T := [])
    [(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))

def plan101 : Reduces [(0,1),(2,3),(5,0),(5,2)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(5,2)])
    [(0,true),(2,true),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 3) (v := 2) (s := 5) (T := [(1,5)])
    [(1,true),(2,true),(0,false)] (by decide) (by decide)
    (.step (r := 3) (v := 5) (s := 1) (T := [])
    [(0,false),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan102 : Reduces [(1,2),(2,3),(5,0),(5,2)] (model .fork) :=
  .step (r := 0) (v := 5) (s := 2) (T := [(1,2),(2,3)])
    [(2,true),(3,false),(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide))

def plan103 : Reduces [(0,1),(1,2),(2,3),(5,0),(5,2)] (model .tail) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(5,2)])
    [(0,true),(3,true),(1,false),(2,false),(4,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(5,2)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 2) (T := [(2,3)])
    [(0,true),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))))

def plan104 : Reduces [(3,4),(5,0),(5,2)] (model .two) :=
  .step (r := 0) (v := 5) (s := 2) (T := [(3,4)])
    [(1,true),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))

def plan105 : Reduces [(0,1),(3,4),(5,0),(5,2)] (model .two) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(3,4),(5,2)])
    [(0,true),(2,true),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 2) (T := [(3,4)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan106 : Reduces [(1,2),(3,4),(5,0),(5,2)] (model .two) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(3,4),(5,0)])
    [(0,false),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 1) (v := 5) (s := 0) (T := [(3,4)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))

def plan107 : Reduces [(0,1),(1,2),(3,4),(5,0),(5,2)] (model .apart) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(3,4),(5,2)])
    [(0,true),(3,true),(1,false),(2,false),(4,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(3,4),(5,2)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 5) (T := [(3,4)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.done [(1,false),(0,false)] (by decide))))

def plan108 : Reduces [(2,3),(3,4),(5,0),(5,2)] (model .rod) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(3,4),(5,0)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(5,0)])
    [(0,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 4) (v := 5) (s := 0) (T := [])
    [(0,true),(1,false)] (by decide) (by decide)
    (.done [(0,false)] (by decide))))

def plan109 : Reduces [(0,1),(2,3),(3,4),(5,0),(5,2)] (model .rod) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(3,4),(5,2)])
    [(0,true),(3,true),(1,false),(2,false),(4,false)] (by decide) (by decide)
    (.step (r := 3) (v := 2) (s := 5) (T := [(1,5),(3,4)])
    [(1,true),(3,true),(0,false),(2,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(1,5)])
    [(0,true),(2,false),(1,false)] (by decide) (by decide)
    (.step (r := 4) (v := 5) (s := 1) (T := [])
    [(0,true),(1,true)] (by decide) (by decide)
    (.done [(0,false)] (by decide)))))

def plan110 : Reduces [(1,2),(2,3),(3,4),(5,0),(5,2)] (model .fork) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(1,2),(5,0),(5,2)])
    [(1,false),(2,false),(0,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 0) (v := 5) (s := 2) (T := [(2,4),(1,2)])
    [(2,true),(3,false),(0,false),(1,false)] (by decide) (by decide)
    (.done [(0,true),(1,false),(2,true)] (by decide)))

def plan111 : Reduces [(0,1),(1,2),(2,3),(3,4),(5,0),(5,2)] (model .tail) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(3,4),(5,2)])
    [(0,true),(4,true),(1,false),(2,false),(3,false),(5,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(3,4),(5,2)])
    [(0,true),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 2) (v := 3) (s := 4) (T := [(5,2),(5,2)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.step (r := 2) (v := 5) (s := 2) (T := [(2,4)])
    [(1,true),(2,false),(0,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide)))))

def plan112 : Reduces [(4,5),(5,0),(5,2)] (model .fork) :=
  .done [(0,true),(1,false),(2,false)] (by decide)

def plan113 : Reduces [(0,1),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(4,5),(5,2)])
    [(0,true),(2,true),(1,false),(3,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide))

def plan114 : Reduces [(1,2),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(4,5),(5,0)])
    [(0,false),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide))

def plan115 : Reduces [(0,1),(1,2),(4,5),(5,0),(5,2)] (model .tail) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(4,5),(5,2)])
    [(0,true),(3,true),(1,false),(2,false),(4,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(4,5),(5,2)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 5) (T := [(4,5)])
    [(0,false),(2,true),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,true)] (by decide))))

def plan116 : Reduces [(2,3),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(4,5),(5,0)])
    [(0,true),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide))

def plan117 : Reduces [(0,1),(2,3),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(4,5),(5,2)])
    [(0,true),(3,true),(1,false),(2,false),(4,false)] (by decide) (by decide)
    (.step (r := 3) (v := 2) (s := 5) (T := [(1,5),(4,5)])
    [(1,true),(3,true),(0,false),(2,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,true)] (by decide)))

def plan118 : Reduces [(1,2),(2,3),(4,5),(5,0),(5,2)] (model .tree) :=
  .done [(4,false),(2,true),(3,false),(0,true),(1,false)] (by decide)

def plan119 : Reduces [(0,1),(1,2),(2,3),(4,5),(5,0),(5,2)] (model .cycle) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(4,5),(5,2)])
    [(0,true),(4,true),(1,false),(2,false),(3,false),(5,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(4,5),(5,2)])
    [(0,true),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.done [(0,false),(3,false),(2,true),(1,false)] (by decide)))

def plan120 : Reduces [(3,4),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 3) (v := 4) (s := 5) (T := [(5,0),(5,2)])
    [(0,false),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.done [(0,true),(1,false),(2,false)] (by decide))

def plan121 : Reduces [(0,1),(3,4),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(3,4),(4,5),(5,2)])
    [(0,true),(3,true),(1,false),(2,false),(4,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(1,5),(5,2)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide)))

def plan122 : Reduces [(1,2),(3,4),(4,5),(5,0),(5,2)] (model .fork) :=
  .step (r := 1) (v := 2) (s := 5) (T := [(3,4),(4,5),(5,0)])
    [(0,false),(4,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(1,5),(5,0)])
    [(1,false),(2,false),(0,false),(3,false)] (by decide) (by decide)
    (.done [(0,true),(1,true),(2,false)] (by decide)))

def plan123 : Reduces [(0,1),(1,2),(3,4),(4,5),(5,0),(5,2)] (model .tail) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(3,4),(4,5),(5,2)])
    [(0,true),(4,true),(1,false),(2,false),(3,false),(5,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(3,4),(4,5),(5,2)])
    [(0,true),(1,false),(2,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 5) (v := 2) (s := 5) (T := [(3,4),(4,5)])
    [(0,false),(3,true),(1,false),(2,false)] (by decide) (by decide)
    (.step (r := 3) (v := 4) (s := 5) (T := [(5,5)])
    [(1,false),(2,false),(0,false)] (by decide) (by decide)
    (.done [(1,false),(0,true)] (by decide)))))

def plan124 : Reduces [(2,3),(3,4),(4,5),(5,0),(5,2)] (model .tail) :=
  .step (r := 3) (v := 2) (s := 5) (T := [(3,4),(4,5),(5,0)])
    [(0,true),(4,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(4,5),(5,0)])
    [(0,true),(1,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 4) (s := 5) (T := [(5,0)])
    [(0,false),(1,false),(2,false)] (by decide) (by decide)
    (.done [(0,false),(1,false)] (by decide))))

def plan125 : Reduces [(0,1),(2,3),(3,4),(4,5),(5,0),(5,2)] (model .tail) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(2,3),(3,4),(4,5),(5,2)])
    [(0,true),(4,true),(1,false),(2,false),(3,false),(5,false)] (by decide) (by decide)
    (.step (r := 3) (v := 2) (s := 5) (T := [(1,5),(3,4),(4,5)])
    [(1,true),(4,true),(0,false),(2,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 3) (s := 4) (T := [(1,5),(4,5)])
    [(0,true),(2,false),(1,false),(3,false)] (by decide) (by decide)
    (.step (r := 5) (v := 4) (s := 5) (T := [(1,5)])
    [(0,false),(2,false),(1,false)] (by decide) (by decide)
    (.done [(0,false),(1,true)] (by decide)))))

def plan126 : Reduces [(1,2),(2,3),(3,4),(4,5),(5,0),(5,2)] (model .cycle) :=
  .step (r := 2) (v := 3) (s := 4) (T := [(1,2),(4,5),(5,0),(5,2)])
    [(1,false),(2,false),(0,false),(3,false),(4,false),(5,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(1,2),(5,0),(5,2)])
    [(0,false),(2,false),(1,false),(3,false),(4,false)] (by decide) (by decide)
    (.done [(0,false),(3,true),(1,true),(2,false)] (by decide)))

def plan127 : Reduces [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(5,2)] (model .eight) :=
  .step (r := 1) (v := 0) (s := 5) (T := [(1,2),(2,3),(3,4),(4,5),(5,2)])
    [(0,true),(5,true),(1,false),(2,false),(3,false),(4,false),(6,false)] (by decide) (by decide)
    (.step (r := 5) (v := 1) (s := 2) (T := [(2,3),(3,4),(4,5),(5,2)])
    [(0,true),(1,false),(2,false),(3,false),(4,false),(5,false)] (by decide) (by decide)
    (.step (r := 2) (v := 3) (s := 4) (T := [(5,2),(4,5),(5,2)])
    [(1,false),(2,false),(0,false),(3,false),(4,false)] (by decide) (by decide)
    (.step (r := 2) (v := 4) (s := 5) (T := [(5,2),(5,2)])
    [(0,false),(2,false),(1,false),(3,false)] (by decide) (by decide)
    (.done [(2,false),(0,true),(1,false)] (by decide)))))

set_option maxHeartbeats 16000000 in
theorem plan (m : Mask) : Nonempty (Reduces (edges m) (model (kind m))) := by
  fin_cases m
  · exact ⟨plan0⟩
  · exact ⟨plan1⟩
  · exact ⟨plan2⟩
  · exact ⟨plan3⟩
  · exact ⟨plan4⟩
  · exact ⟨plan5⟩
  · exact ⟨plan6⟩
  · exact ⟨plan7⟩
  · exact ⟨plan8⟩
  · exact ⟨plan9⟩
  · exact ⟨plan10⟩
  · exact ⟨plan11⟩
  · exact ⟨plan12⟩
  · exact ⟨plan13⟩
  · exact ⟨plan14⟩
  · exact ⟨plan15⟩
  · exact ⟨plan16⟩
  · exact ⟨plan17⟩
  · exact ⟨plan18⟩
  · exact ⟨plan19⟩
  · exact ⟨plan20⟩
  · exact ⟨plan21⟩
  · exact ⟨plan22⟩
  · exact ⟨plan23⟩
  · exact ⟨plan24⟩
  · exact ⟨plan25⟩
  · exact ⟨plan26⟩
  · exact ⟨plan27⟩
  · exact ⟨plan28⟩
  · exact ⟨plan29⟩
  · exact ⟨plan30⟩
  · exact ⟨plan31⟩
  · exact ⟨plan32⟩
  · exact ⟨plan33⟩
  · exact ⟨plan34⟩
  · exact ⟨plan35⟩
  · exact ⟨plan36⟩
  · exact ⟨plan37⟩
  · exact ⟨plan38⟩
  · exact ⟨plan39⟩
  · exact ⟨plan40⟩
  · exact ⟨plan41⟩
  · exact ⟨plan42⟩
  · exact ⟨plan43⟩
  · exact ⟨plan44⟩
  · exact ⟨plan45⟩
  · exact ⟨plan46⟩
  · exact ⟨plan47⟩
  · exact ⟨plan48⟩
  · exact ⟨plan49⟩
  · exact ⟨plan50⟩
  · exact ⟨plan51⟩
  · exact ⟨plan52⟩
  · exact ⟨plan53⟩
  · exact ⟨plan54⟩
  · exact ⟨plan55⟩
  · exact ⟨plan56⟩
  · exact ⟨plan57⟩
  · exact ⟨plan58⟩
  · exact ⟨plan59⟩
  · exact ⟨plan60⟩
  · exact ⟨plan61⟩
  · exact ⟨plan62⟩
  · exact ⟨plan63⟩
  · exact ⟨plan64⟩
  · exact ⟨plan65⟩
  · exact ⟨plan66⟩
  · exact ⟨plan67⟩
  · exact ⟨plan68⟩
  · exact ⟨plan69⟩
  · exact ⟨plan70⟩
  · exact ⟨plan71⟩
  · exact ⟨plan72⟩
  · exact ⟨plan73⟩
  · exact ⟨plan74⟩
  · exact ⟨plan75⟩
  · exact ⟨plan76⟩
  · exact ⟨plan77⟩
  · exact ⟨plan78⟩
  · exact ⟨plan79⟩
  · exact ⟨plan80⟩
  · exact ⟨plan81⟩
  · exact ⟨plan82⟩
  · exact ⟨plan83⟩
  · exact ⟨plan84⟩
  · exact ⟨plan85⟩
  · exact ⟨plan86⟩
  · exact ⟨plan87⟩
  · exact ⟨plan88⟩
  · exact ⟨plan89⟩
  · exact ⟨plan90⟩
  · exact ⟨plan91⟩
  · exact ⟨plan92⟩
  · exact ⟨plan93⟩
  · exact ⟨plan94⟩
  · exact ⟨plan95⟩
  · exact ⟨plan96⟩
  · exact ⟨plan97⟩
  · exact ⟨plan98⟩
  · exact ⟨plan99⟩
  · exact ⟨plan100⟩
  · exact ⟨plan101⟩
  · exact ⟨plan102⟩
  · exact ⟨plan103⟩
  · exact ⟨plan104⟩
  · exact ⟨plan105⟩
  · exact ⟨plan106⟩
  · exact ⟨plan107⟩
  · exact ⟨plan108⟩
  · exact ⟨plan109⟩
  · exact ⟨plan110⟩
  · exact ⟨plan111⟩
  · exact ⟨plan112⟩
  · exact ⟨plan113⟩
  · exact ⟨plan114⟩
  · exact ⟨plan115⟩
  · exact ⟨plan116⟩
  · exact ⟨plan117⟩
  · exact ⟨plan118⟩
  · exact ⟨plan119⟩
  · exact ⟨plan120⟩
  · exact ⟨plan121⟩
  · exact ⟨plan122⟩
  · exact ⟨plan123⟩
  · exact ⟨plan124⟩
  · exact ⟨plan125⟩
  · exact ⟨plan126⟩
  · exact ⟨plan127⟩

def reduced (m : Mask) : Atlas (Figure m) (model (kind m)) :=
  realize (display m) (Classical.choice (plan m))


end Arche.Lessons.Astra.ClaimsDevTopNearnessHomeomorphismTestsTheSameSpace1.Reduction
end

