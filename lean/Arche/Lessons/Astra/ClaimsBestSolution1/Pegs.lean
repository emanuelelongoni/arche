import Arche.Lessons.Games.Solitaire

namespace Arche.Lessons.Astra.ClaimsBestSolution1.Pegs

open Arche.Lessons.Games.Solitaire Relation

abbrev play := ReflTransGen legal

lemma onBoard {s : List P} (h : play start s) : ∀ p ∈ s, p ∈ board := by
  cases h with
  | refl => exact fun _ hp => List.mem_of_mem_erase hp
  | tail _ hm => exact hm.2

/-- At each possible noncentral end, reversing the roles of the last two
pegs gives a jump into the centre. There is only one possible incoming line. -/
lemma reroute {s : List P} {r : P} (hs : play start s) (hm : legal s [r])
    (hr : r ∈ ([(3,0),(-3,0),(0,3),(0,-3)] : List P)) : legal s [(0,0)] := by
  refine ⟨?_, by simp; decide⟩
  cases hm.1 with
  | @jump u p q z before after h _ =>
    have hz : z :: u = [r] := List.perm_singleton.mp after.symm
    obtain ⟨rfl, rfl⟩ := List.cons.inj hz
    have hp := onBoard hs p (before.mem_iff.mpr (by simp))
    have hq := onBoard hs q (before.mem_iff.mpr (by simp))
    have check : ∀ p ∈ board, ∀ q ∈ board, ∀ r ∈ ([(3,0),(-3,0),(0,3),(0,-3)] : List P),
        line p q r → line q p (0,0) ∧ p ≠ (0,0) ∧ q ≠ (0,0) := by
      unfold line
      decide +kernel
    have changeLine := check _ hp _ hq _ hr h
    apply Move.jump (before.trans (List.Perm.swap _ _ _)) (List.Perm.refl _) changeLine.1
    rw [before.mem_iff]
    simp [Ne.symm changeLine.2.1, Ne.symm changeLine.2.2]

theorem last_peg (r : P) (h : play start [r]) :
    r ∈ ([(0,0),(3,0),(-3,0),(0,3),(0,-3)] : List P) ∧ play start [(0,0)] := by
  have allowed := solitaire r h
  refine ⟨allowed, ?_⟩
  rcases List.mem_cons.mp allowed with rfl | hr
  · exact h
  obtain ⟨s, hs, hm⟩ : ∃ s, play start s ∧ legal s [r] := by
    rcases ReflTransGen.cases_tail h with eq | ⟨s, hs, hm⟩
    · have e := congrArg List.length eq
      have n : start.length = 32 := by decide
      simp [n] at e
    · exact ⟨s, hs, hm⟩
  exact hs.tail (reroute hs hm hr)


abbrev Colour := V × V
def colours (p : P) : Colour := (paint true p, paint false p)

variable {G : Type*} [AddCommGroup G]

def Observation (f : P → G) : Prop :=
  ∀ p ∈ board, ∀ q ∈ board, ∀ r ∈ board, line p q r → f p + f q = f r

lemma colour_observation : Observation colours := by
  intro p _ q _ r _ h
  have e (b : Bool) : paint b p + paint b q = paint b r := by
    unfold paint
    apply triple
    cases b <;> simp <;> unfold line at h <;> omega
  exact Prod.ext (e true) (e false)

lemma twice {f : P → G} (h : Observation f) {p q r : P}
    (hp : p ∈ board) (hq : q ∈ board) (hr : r ∈ board) (a : line p q r) :
    f q + f q = 0 := by
  have rev : line r q p := by unfold line at *; omega
  apply add_left_cancel (a := f p)
  rw [← add_assoc, h p hp q hq r hr a, h r hr q hq p hp rev, add_zero]

lemma determined {f g : P → G} (hf : Observation f) (hg : Observation g)
    (a : f (0,0) = g (0,0)) (b : f (1,0) = g (1,0))
    (c : f (0,1) = g (0,1)) (d : f (1,1) = g (1,1)) :
    ∀ p ∈ board, f p = g p := by
  have step (p q r : P) (e : f p = g p) (e' : f q = g q)
      (hp : p ∈ board) (hq : q ∈ board) (hr : r ∈ board) (h : line p q r) :
      f r = g r := by rw [← hf p hp q hq r hr h, ← hg p hp q hq r hr h, e, e']

  have l4 := step (0,0) (1,0) (2,0) a b (by decide) (by decide) (by decide) (by unfold line; decide)
  have l5 := step (0,0) (0,1) (0,2) a c (by decide) (by decide) (by decide) (by unfold line; decide)
  have l6 := step (1,0) (0,0) (-1,0) b a (by decide) (by decide) (by decide) (by unfold line; decide)
  have l7 := step (1,0) (1,1) (1,2) b d (by decide) (by decide) (by decide) (by unfold line; decide)
  have l8 := step (1,0) (2,0) (3,0) b l4 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l9 := step (0,1) (0,0) (0,-1) c a (by decide) (by decide) (by decide) (by unfold line; decide)
  have l10 := step (0,1) (1,1) (2,1) c d (by decide) (by decide) (by decide) (by unfold line; decide)
  have l11 := step (0,1) (0,2) (0,3) c l5 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l12 := step (1,1) (1,0) (1,-1) d b (by decide) (by decide) (by decide) (by unfold line; decide)
  have l13 := step (1,1) (0,1) (-1,1) d c (by decide) (by decide) (by decide) (by unfold line; decide)
  have l14 := step (1,1) (1,2) (1,3) d l7 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l15 := step (1,1) (2,1) (3,1) d l10 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l16 := step (0,0) (-1,0) (-2,0) a l6 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l17 := step (0,0) (0,-1) (0,-2) a l9 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l18 := step (1,0) (1,-1) (1,-2) b l12 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l19 := step (0,1) (-1,1) (-2,1) c l13 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l20 := step (-1,0) (-1,1) (-1,2) l6 l13 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l21 := step (-1,0) (-2,0) (-3,0) l6 l16 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l22 := step (0,-1) (1,-1) (2,-1) l9 l12 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l23 := step (0,-1) (0,-2) (0,-3) l9 l17 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l24 := step (1,-1) (0,-1) (-1,-1) l12 l9 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l25 := step (1,-1) (1,-2) (1,-3) l12 l18 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l26 := step (1,-1) (2,-1) (3,-1) l12 l22 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l27 := step (-1,1) (-2,1) (-3,1) l13 l19 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l28 := step (-1,1) (-1,2) (-1,3) l13 l20 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l29 := step (-1,0) (-1,-1) (-1,-2) l6 l24 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l30 := step (0,-1) (-1,-1) (-2,-1) l9 l24 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l31 := step (-1,-1) (-1,-2) (-1,-3) l24 l29 (by decide) (by decide) (by decide) (by unfold line; decide)
  have l32 := step (-1,-1) (-2,-1) (-3,-1) l24 l30 (by decide) (by decide) (by decide) (by unfold line; decide)
  intro p hp
  simp only [board, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption


/-- Coordinates relative to the four middle holes in reading order. -/
def coords (u : Colour) : Colour :=
  ((u.1.1 + u.1.2 + u.2.2, u.1.1 + u.2.1 + u.2.2),
   (u.1.1 + u.2.1, u.1.2 + u.2.2))

lemma coords_add (u v : Colour) : coords (u + v) = coords u + coords v := by
  simp only [coords, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  congr 2 <;> abel

def bit (a : G) (i : ZMod 2) : G := if i = 0 then 0 else a

lemma bit_add (a : G) (h : a + a = 0) (i j : ZMod 2) :
    bit a (i+j) = bit a i + bit a j := by
  have cases2 : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases cases2 i with rfl | rfl <;> rcases cases2 j with rfl | rfl <;>
    simp [bit, h, show (1 : ZMod 2) + 1 = 0 by decide]

def combine (a b c d : G) (u : Colour) :=
  bit a (coords u).1.1 + bit b (coords u).1.2 + bit c (coords u).2.1 + bit d (coords u).2.2

def decoder (a b c d : G) (ha : a + a = 0) (hb : b + b = 0)
    (hc : c + c = 0) (hd : d + d = 0) : Colour →+ G where
  toFun := combine a b c d
  map_zero' := by simp [combine, bit, coords]
  map_add' u v := by
    simp only [combine, coords_add, Prod.fst_add, Prod.snd_add,
      bit_add a ha, bit_add b hb, bit_add c hc, bit_add d hd]
    abel

lemma span_all (u : Colour) :
    combine (colours (0,0)) (colours (1,0)) (colours (0,1)) (colours (1,1)) u = u := by
  revert u
  decide +kernel


lemma from_four (φ : Colour →+ G) (u : Colour) :
    φ u = combine (φ (colours (0,0))) (φ (colours (1,0)))
      (φ (colours (0,1))) (φ (colours (1,1))) u := by
  conv_lhs => rw [← span_all u]
  simp [combine, bit, apply_ite φ]

theorem universal (f : P → G) (hf : Observation f) :
    ∃! φ : Colour →+ G, ∀ p ∈ board, φ (colours p) = f p := by
  have ha := twice hf (p := (-1,0)) (q := (0,0)) (r := (1,0)) (by decide)
    (by decide) (by decide) (by unfold line; decide)
  have hb := twice hf (p := (0,0)) (q := (1,0)) (r := (2,0)) (by decide)
    (by decide) (by decide) (by unfold line; decide)
  have hc := twice hf (p := (-1,1)) (q := (0,1)) (r := (1,1)) (by decide)
    (by decide) (by decide) (by unfold line; decide)
  have hd := twice hf (p := (0,1)) (q := (1,1)) (r := (2,1)) (by decide)
    (by decide) (by decide) (by unfold line; decide)
  let φ := decoder _ _ _ _ ha hb hc hd
  have hφ : Observation (fun p => φ (colours p)) := by
    intro p hp q hq r hr h
    rw [← map_add, colour_observation p hp q hq r hr h]
  refine ⟨φ, determined hφ hf ?_ ?_ ?_ ?_, ?_⟩
  · have eq : coords (colours (0,0)) = ((1,0),(0,0)) := by decide
    change combine _ _ _ _ _ = _
    simp [combine, eq, bit]
  · have eq : coords (colours (1,0)) = ((0,1),(0,0)) := by decide
    change combine _ _ _ _ _ = _
    simp [combine, eq, bit]
  · have eq : coords (colours (0,1)) = ((0,0),(1,0)) := by decide
    change combine _ _ _ _ _ = _
    simp [combine, eq, bit]
  · have eq : coords (colours (1,1)) = ((0,0),(0,1)) := by decide
    change combine _ _ _ _ _ = _
    simp [combine, eq, bit]
  · intro ψ hs
    apply AddMonoidHom.ext
    intro u
    rw [from_four, hs (0,0) (by decide), hs (1,0) (by decide),
      hs (0,1) (by decide), hs (1,1) (by decide)]
    rfl


lemma colour_twice : ∀ u : Colour, u + u = 0 := by decide

/-- The four generators and exponent two, as in the actual text. -/
theorem four_generators (f : P → G) (hf : Observation f) :
    Observation colours ∧ (∃! φ : Colour →+ G, ∀ p ∈ board, φ (colours p) = f p) ∧
    (∀ p ∈ board, f p ∈ AddSubgroup.closure ({f (0,0), f (1,0), f (0,1), f (1,1)} : Set G)) ∧
    ∀ x ∈ AddSubgroup.closure ({f (0,0), f (1,0), f (0,1), f (1,1)} : Set G), x + x = 0 := by
  refine ⟨colour_observation, universal f hf, ?_⟩
  let S : Set G := {f (0,0), f (1,0), f (0,1), f (1,1)}
  obtain ⟨φ, hφ, _⟩ := universal f hf
  have he : AddSubgroup.closure S = φ.range := by
    apply le_antisymm
    · rw [AddSubgroup.closure_le]
      intro x hx
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨_, hφ (0,0) (by decide)⟩
      · exact ⟨_, hφ (1,0) (by decide)⟩
      · exact ⟨_, hφ (0,1) (by decide)⟩
      · exact ⟨_, hφ (1,1) (by decide)⟩
    · rintro _ ⟨u, rfl⟩
      have part (x : G) (hx : x ∈ S) (i : ZMod 2) : bit x i ∈ AddSubgroup.closure S := by
        unfold bit
        split
        · exact zero_mem _
        · exact AddSubgroup.subset_closure hx
      rw [from_four, hφ (0,0) (by decide), hφ (1,0) (by decide),
        hφ (0,1) (by decide), hφ (1,1) (by decide)]
      unfold combine
      repeat' apply add_mem
      all_goals exact part _ (by simp [S]) _
  change (∀ p ∈ board, f p ∈ AddSubgroup.closure S) ∧
    ∀ x ∈ AddSubgroup.closure S, x + x = 0
  rw [he]
  refine ⟨fun p hp => ⟨_, hφ p hp⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← map_add, colour_twice, map_zero]


/-- Two generators cannot replace four: their binary combinations cannot
cover the sixteen sums of the values on the central square. -/
theorem no_pair (x y : Colour) :
    ¬ ∀ p ∈ board, colours p ∈ AddSubgroup.closure ({x,y} : Set Colour) := by
  let φ : V →+ Colour :=
    { toFun := fun u => bit x u.1 + bit y u.2
      map_zero' := by simp [bit]
      map_add' := by
        intro u v
        simp only [Prod.fst_add, Prod.snd_add, bit_add x (colour_twice x),
          bit_add y (colour_twice y)]
        abel }
  have le : AddSubgroup.closure ({x,y} : Set Colour) ≤ φ.range := by
    rw [AddSubgroup.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨(1,0), by simp [φ, bit]⟩
    · exact ⟨(0,1), by simp [φ, bit]⟩
  intro hall
  have sur : Function.Surjective φ := by
    intro u
    change u ∈ φ.range
    have part (p : P) (hp : p ∈ board) (i : ZMod 2) : bit (colours p) i ∈ φ.range := by
      unfold bit
      split
      · exact zero_mem _
      · exact le (hall p hp)
    rw [← span_all u]
    unfold combine
    repeat' apply add_mem
    all_goals exact part _ (by decide) _
  have bound := Fintype.card_le_of_surjective φ sur
  rw [show Fintype.card Colour = 16 by decide, show Fintype.card V = 4 by decide] at bound
  omega

end Arche.Lessons.Astra.ClaimsBestSolution1.Pegs
