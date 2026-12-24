import Arche.Lessons.Knots.CodeShared
import Arche.Lessons.Knots.CodeFaces
import Arche.Lessons.Knots.CodeKinkDrawing
import TauCeti.KnotTheory.PDCode.ClaspInsertion.Basic

/-!
A clasp on the wrong side of a loop. The clasp move of the atom is `TauCeti.PDCode.insertClasp`: its
two new crossings `a` and `b` are the last two, and its six new edges are listed in `new_edges`.
-/

namespace Arche.Lessons.Knots.CodeFalseClasp
open TauCeti TauCeti.PDCode Equiv Equiv.Perm CodeShared

/-- The circle with one kink: the edges `(c,0) - (c,1)` and `(c,2) - (c,3)`, and any `ε`. -/
def circle (ε : Bool) : PDCode 1 where
  halfEdge := 1
  edgePair := kink.edgePair
  crossinglessComponentCount := 0
  overPair := fun _ => ε

/-- The end `(c,k)` of the circle. -/
def C (k : Fin 4) : Fin (4 * 1) := crossingSlotEquiv 1 (0, k)

theorem C_injective : Function.Injective C := fun k l h => by simpa [C] using h

theorem exists_C (h : Fin (4 * 1)) : ∃ k, h = C k := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv 1).surjective h
  obtain rfl : i = 0 := Fin.ext (by omega)
  exact ⟨k, rfl⟩

variable (ε δ : Bool)

theorem circle_edges : (circle ε).edgePair.val (C 0) = C 1 ∧ (circle ε).edgePair.val (C 1) = C 0 ∧
    (circle ε).edgePair.val (C 2) = C 3 ∧ (circle ε).edgePair.val (C 3) = C 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine (kink_edgePair_apply 0 _).trans (congrArg _ ?_)
  · rw [slotSmoothing_true_zero]
  · rw [slotSmoothing_true_one]
  · rw [slotSmoothing_true_two]
  · rw [slotSmoothing_true_three]

theorem circle_r (k : Fin 4) : (circle ε).crossingRotation (C k) = C (k + 1) :=
  (circle ε).crossingRotation_crossing 0 k

/-- Step 1. The values `w(0) = 0`, `w(1) = 3`, `w(2) = 2`, `w(3) = 1`. -/
theorem circle_w : (circle ε).facePerm (C 0) = C 0 ∧ (circle ε).facePerm (C 1) = C 3 ∧
    (circle ε).facePerm (C 2) = C 2 ∧ (circle ε).facePerm (C 3) = C 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := circle_edges ε
  simp only [facePerm_apply, circle_r]
  exact ⟨h1, h2, h3, h0⟩

/-- The walks `{0}`, `{1,3}`, `{2}` of the circle with a kink. -/
def circleWalk (h : Fin (4 * 1)) : Fin 3 := ![0, 1, 2, 1] ((crossingSlotEquiv 1).symm h).2

theorem circleWalk_C (k : Fin 4) : circleWalk (C k) = ![0, 1, 2, 1] k := by
  simp [circleWalk, C]

theorem circleWalk_w (h : Fin (4 * 1)) : circleWalk ((circle ε).facePerm h) = circleWalk h := by
  obtain ⟨h0, h1, h2, h3⟩ := circle_w ε
  obtain ⟨k, rfl⟩ := exists_C h
  fin_cases k
  · exact congrArg _ h0
  · exact (congrArg _ h1).trans ((circleWalk_C 3).trans (circleWalk_C 1).symm)
  · exact congrArg _ h2
  · exact (congrArg _ h3).trans ((circleWalk_C 1).trans (circleWalk_C 3).symm)

/-- The circle with a kink has three face walks. -/
theorem circle_faceCount : (circle ε).faceCount = 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := circle_w ε
  have s13 : (circle ε).facePerm.SameCycle (C 1) (C 3) := ⟨1, by rw [zpow_one, h1]⟩
  rw [faceCount_def, orbitCount_of_label _ circleWalk (circleWalk_w ε) ?_ ?_, Nat.card_fin]
  · intro j
    fin_cases j
    exacts [⟨C 0, circleWalk_C 0⟩, ⟨C 1, circleWalk_C 1⟩, ⟨C 2, circleWalk_C 2⟩]
  · intro x y hxy
    obtain ⟨k, rfl⟩ := exists_C x
    obtain ⟨l, rfl⟩ := exists_C y
    rw [circleWalk_C, circleWalk_C] at hxy
    fin_cases k <;> fin_cases l <;>
      first
        | exact SameCycle.refl _ _
        | exact s13
        | exact s13.symm
        | exact absurd hxy (by decide)

/-- Every end of the circle comes from `(c,0)` by the steps `r`. -/
theorem circle_connected : (circle ε).toPermutationTriple.IsConnected := by
  refine isConnected_of_steps _ (C 0) fun S h0 _ hr h => ?_
  have h1 := hr _ h0
  rw [circle_r] at h1
  have h2 := hr _ h1
  rw [circle_r] at h2
  have h3 := hr _ h2
  rw [circle_r] at h3
  obtain ⟨k, rfl⟩ := exists_C h
  fin_cases k
  exacts [h0, h1, h2, h3]

/-- Step 1. The corners of `p' = (c,0)` and `q = (c,3)` belong to different face walks. -/
theorem corners_differ : (circle ε).face (C 0) ≠ (circle ε).face (C 3) := by
  rw [Ne, face_eq_face_iff]
  intro h
  have := label_eq_of_sameCycle _ circleWalk (circleWalk_w ε) h
  rw [circleWalk_C, circleWalk_C] at this
  exact absurd this (by decide)

theorem q_ne_p : C 3 ≠ C 1 := fun h => absurd (C_injective h) (by decide)
theorem q_ne_p' : C 3 ≠ (circle ε).edgePair.val (C 1) := by
  rw [(circle_edges ε).2.1]
  exact fun h => absurd (C_injective h) (by decide)

/-- The code after the clasp along `p = (c,1)`, `p' = (c,0)`, `q = (c,3)`, `q' = (c,2)`. -/
def clasped : PDCode 3 := (circle ε).insertClasp (C 1) (C 3) δ q_ne_p (q_ne_p' ε)

/-- The twelve ends `c_k`, `a_k`, `b_k` of the new code. -/
def c' (k : Fin 4) : Fin (4 * 3) := crossingSlotEquiv 3 (0, k)
def a' (k : Fin 4) : Fin (4 * 3) := crossingSlotEquiv 3 (1, k)
def b' (k : Fin 4) : Fin (4 * 3) := crossingSlotEquiv 3 (2, k)

theorem exists_end (h : Fin (4 * 3)) : ∃ k, h = c' k ∨ h = a' k ∨ h = b' k := by
  obtain ⟨⟨i, k⟩, rfl⟩ := (crossingSlotEquiv 3).surjective h
  refine ⟨k, ?_⟩
  fin_cases i
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]

theorem c'_eq (k : Fin 4) : c' k = halfEdgeSuccEquiv 2 (.inl (halfEdgeSuccEquiv 1 (.inl (C k)))) :=
  rfl
theorem a'_eq (k : Fin 4) : a' k = halfEdgeSuccEquiv 2 (.inl (halfEdgeSuccEquiv 1 (.inr k))) := by
  rw [← crossingSlotEquiv_succ_last, ← crossingSlotEquiv_succ_castSucc]; rfl
theorem b'_eq (k : Fin 4) : b' k = halfEdgeSuccEquiv 2 (.inr k) := by
  rw [← crossingSlotEquiv_succ_last]; rfl

/-- The six new edges `c₁-a₀`, `c₃-a₁`, `c₀-b₃`, `c₂-b₂`, `a₂-b₁`, `a₃-b₀`, in both directions. -/
theorem new_edges :
    ((clasped ε δ).edgePair.val (c' 1) = a' 0 ∧ (clasped ε δ).edgePair.val (a' 0) = c' 1) ∧
    ((clasped ε δ).edgePair.val (c' 3) = a' 1 ∧ (clasped ε δ).edgePair.val (a' 1) = c' 3) ∧
    ((clasped ε δ).edgePair.val (c' 0) = b' 3 ∧ (clasped ε δ).edgePair.val (b' 3) = c' 0) ∧
    ((clasped ε δ).edgePair.val (c' 2) = b' 2 ∧ (clasped ε δ).edgePair.val (b' 2) = c' 2) ∧
    ((clasped ε δ).edgePair.val (a' 2) = b' 1 ∧ (clasped ε δ).edgePair.val (b' 1) = a' 2) ∧
    ((clasped ε δ).edgePair.val (a' 3) = b' 0 ∧ (clasped ε δ).edgePair.val (b' 0) = a' 3) := by
  obtain ⟨-, h1, -, h3⟩ := circle_edges ε
  have hp := insertClasp_edgePair_inl_inl_apply_self (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε)
  have hq := insertClasp_edgePair_inl_inl_apply_right (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε)
  rw [h1] at hp
  rw [h3] at hq
  simp only [c'_eq, a'_eq, b'_eq, clasped]
  refine ⟨⟨insertClasp_edgePair_inl_inl_self (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε),
      insertClasp_edgePair_inl_inr_zero (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε)⟩,
    ⟨insertClasp_edgePair_inl_inl_right (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε),
      insertClasp_edgePair_inl_inr_one (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε)⟩, ⟨hp, ?_⟩, ⟨hq, ?_⟩,
    ⟨insertClasp_edgePair_inl_inr_two (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε),
      insertClasp_edgePair_inr_one (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε)⟩,
    insertClasp_edgePair_inl_inr_three (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε),
    insertClasp_edgePair_inr_zero (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε)⟩
  · rw [← hp, PerfectMatching.apply_apply]
  · rw [← hq, PerfectMatching.apply_apply]

theorem new_r (k : Fin 4) : (clasped ε δ).crossingRotation (c' k) = c' (k + 1) ∧
    (clasped ε δ).crossingRotation (a' k) = a' (k + 1) ∧
    (clasped ε δ).crossingRotation (b' k) = b' (k + 1) := by
  have hc : ∀ k, (clasped ε δ).halfEdge (crossingSlotEquiv 3 (0, k)) = c' k := fun k =>
    insertClasp_crossing_castSucc_castSucc (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε) 0 k
  have ha : ∀ k, (clasped ε δ).halfEdge (crossingSlotEquiv 3 (1, k)) = a' k := fun k => by
    have := insertClasp_crossing_castSucc_last (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε) k
    rw [← a'_eq] at this
    exact this
  have hb : ∀ k, (clasped ε δ).halfEdge (crossingSlotEquiv 3 (2, k)) = b' k := fun k => by
    have := insertClasp_crossing_last (circle ε) (C 1) (C 3) δ q_ne_p (q_ne_p' ε) k
    rw [← b'_eq] at this
    exact this
  have h0 := (clasped ε δ).crossingRotation_crossing 0 k
  have h1 := (clasped ε δ).crossingRotation_crossing 1 k
  have h2 := (clasped ε δ).crossingRotation_crossing 2 k
  rw [crossing_apply, hc, hc] at h0
  rw [crossing_apply, ha, ha] at h1
  rw [crossing_apply, hb, hb] at h2
  exact ⟨h0, h1, h2⟩

/-- Step 2. The cycles
`c₀ → a₀ → c₃ → b₃ → a₃ → c₁ → b₂ → c₀`, `c₂ → a₁ → b₁ → c₂` and `a₂ → b₀ → a₂` of `w`. -/
theorem new_w :
    ((clasped ε δ).facePerm (c' 0) = a' 0 ∧ (clasped ε δ).facePerm (a' 0) = c' 3 ∧
      (clasped ε δ).facePerm (c' 3) = b' 3 ∧ (clasped ε δ).facePerm (b' 3) = a' 3 ∧
      (clasped ε δ).facePerm (a' 3) = c' 1 ∧ (clasped ε δ).facePerm (c' 1) = b' 2 ∧
      (clasped ε δ).facePerm (b' 2) = c' 0) ∧
    ((clasped ε δ).facePerm (c' 2) = a' 1 ∧ (clasped ε δ).facePerm (a' 1) = b' 1 ∧
      (clasped ε δ).facePerm (b' 1) = c' 2) ∧
    ((clasped ε δ).facePerm (a' 2) = b' 0 ∧ (clasped ε δ).facePerm (b' 0) = a' 2) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩, ⟨e9, e10⟩, e11, e12⟩ := new_edges ε δ
  simp only [facePerm_apply, new_r]
  exact ⟨⟨e1, e4, e5, e12, e2, e7, e6⟩, ⟨e3, e9, e8⟩, e11, e10⟩

/-- The walk of an end: `0`, `1`, `2` are the three cycles in their order. -/
def newWalk (h : Fin (4 * 3)) : Fin 3 :=
  (![![0, 0, 1, 0], ![0, 1, 2, 0], ![2, 1, 0, 0]] : Fin 3 → Fin 4 → Fin 3)
    ((crossingSlotEquiv 3).symm h).1 ((crossingSlotEquiv 3).symm h).2

theorem newWalk_end (k : Fin 4) : newWalk (c' k) = ![0, 0, 1, 0] k ∧
    newWalk (a' k) = ![0, 1, 2, 0] k ∧ newWalk (b' k) = ![2, 1, 0, 0] k := by
  simp [newWalk, c', a', b']

/-- Step 2. The new code has only three face walks. -/
theorem new_faceCount : (clasped ε δ).faceCount = 3 := by
  obtain ⟨⟨w1, w2, w3, w4, w5, w6, w7⟩, ⟨w8, w9, w10⟩, w11, w12⟩ := new_w ε δ
  have step : ∀ {x y}, (clasped ε δ).facePerm x = y → (clasped ε δ).facePerm.SameCycle y x :=
    fun h => SameCycle.symm ⟨1, by rw [zpow_one, h]⟩
  have t1 : (clasped ε δ).facePerm.SameCycle (a' 0) (c' 0) := step w1
  have t2 := (step w2).trans t1
  have t3 := (step w3).trans t2
  have t4 := (step w4).trans t3
  have t5 := (step w5).trans t4
  have t6 := (step w6).trans t5
  have t7 := step w8
  have t8 := (step w9).trans t7
  have t9 := step w11
  /- each end lies in one cycle with `c₀`, `c₂` or `a₂`, according to its label -/
  have rep : ∀ h, (clasped ε δ).facePerm.SameCycle h (![c' 0, c' 2, a' 2] (newWalk h)) := by
    intro h
    obtain ⟨k, rfl | rfl | rfl⟩ := exists_end h
    · rw [(newWalk_end k).1]
      fin_cases k
      exacts [SameCycle.refl _ _, t5, SameCycle.refl _ _, t2]
    · rw [(newWalk_end k).2.1]
      fin_cases k
      exacts [t1, t7, SameCycle.refl _ _, t4]
    · rw [(newWalk_end k).2.2]
      fin_cases k
      exacts [t9, t8, t6, t3]
  rw [faceCount_def, orbitCount_of_label _ newWalk ?_ ?_ ?_, Nat.card_fin]
  · intro h
    obtain ⟨k, rfl | rfl | rfl⟩ := exists_end h <;> fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, w1, w2, w3, w4, w5, w6,
        w7, w8, w9, w10, w11, w12, newWalk_end] <;> rfl
  · intro j
    fin_cases j
    exacts [⟨c' 0, (newWalk_end 0).1⟩, ⟨c' 2, (newWalk_end 2).1⟩, ⟨a' 2, (newWalk_end 2).2.1⟩]
  · intro x y hxy
    have := rep x
    rw [hxy] at this
    exact this.trans (rep y).symm

/-- Step 2. The new code is connected. -/
theorem new_connected : (clasped ε δ).toPermutationTriple.IsConnected := by
  obtain ⟨⟨e1, -⟩, -, ⟨e5, -⟩, -⟩ := new_edges ε δ
  refine isConnected_of_steps _ (c' 0) fun S h0 he hr h => ?_
  have hc : ∀ k, S (c' k) := by
    have h1 := hr _ h0
    rw [(new_r ε δ _).1] at h1
    have h2 := hr _ h1
    rw [(new_r ε δ _).1] at h2
    have h3 := hr _ h2
    rw [(new_r ε δ _).1] at h3
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3]
  have ha : ∀ k, S (a' k) := by
    have h0 := he _ (hc 1)
    rw [e1] at h0
    have h1 := hr _ h0
    rw [(new_r ε δ _).2.1] at h1
    have h2 := hr _ h1
    rw [(new_r ε δ _).2.1] at h2
    have h3 := hr _ h2
    rw [(new_r ε δ _).2.1] at h3
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3]
  have hb : ∀ k, S (b' k) := by
    have h3 := he _ (hc 0)
    rw [e5] at h3
    have h0 := hr _ h3
    rw [(new_r ε δ _).2.2] at h0
    have h1 := hr _ h0
    rw [(new_r ε δ _).2.2] at h1
    have h2 := hr _ h1
    rw [(new_r ε δ _).2.2] at h2
    intro k
    fin_cases k
    exacts [h0, h1, h2, h3]
  obtain ⟨k, rfl | rfl | rfl⟩ := exists_end h
  exacts [hc k, ha k, hb k]

/-- The code of a circle with a kink satisfies the general formula: three walks at one crossing. -/
theorem circle_planar : (circle ε).IsPlanar :=
  (isPlanar_iff_faceCount_eq_of_isConnected (circle_connected ε)).mpr (circle_faceCount ε)

/-- The new code does not: a connected planar code with three crossings has five walks. -/
theorem new_not_planar : ¬ (clasped ε δ).IsPlanar := fun h => by
  have := (isPlanar_iff_faceCount_eq_of_isConnected (new_connected ε δ)).mp h
  rw [new_faceCount] at this
  omega

/-- The circle with a kink has a drawing: two triangles that meet in one crossing. -/
theorem circle_drawing : Nonempty (CodeDrawing.Drawing (circle true)) := by
  have : circle true = kink := PDCode.ext rfl rfl rfl rfl
  rw [this]
  exact ⟨CodeKinkDrawing.drawing⟩

/-- The claim of `top.knots.code.false-any-clasp`: if a connected code has a drawing, then so has
the code after a clasp along any two different edges, without a condition on the corners. -/
def AnyClasp : Prop :=
  ∀ (n : ℕ) (D : PDCode n), Nonempty (CodeDrawing.Drawing D) →
    D.toPermutationTriple.IsConnected → ∀ (p q : Fin (4 * n)) (δ : Bool) (h : q ≠ p)
      (h' : q ≠ D.edgePair.val p), Nonempty (CodeDrawing.Drawing (D.insertClasp p q δ h h'))

/-- top.knots.code.false-any-clasp.witness. The two steps, for each choice of the upper strands:
the circle with a kink is connected, the edges with the ends `p, p'` and `q, q'` are different and
the corners of `p'` and `q` belong to different walks; the new code is connected and has three
crossings and three walks, so it has no drawing. The circle with a kink has a drawing. So the claim
is false. -/
theorem falseAnyClasp :
    (∀ ε δ : Bool,
      ((circle ε).toPermutationTriple.IsConnected ∧ (circle ε).edgePair.val (C 1) = C 0 ∧
        (circle ε).edgePair.val (C 3) = C 2 ∧ (circle ε).face (C 0) ≠ (circle ε).face (C 3)) ∧
      (clasped ε δ).toPermutationTriple.IsConnected ∧ (clasped ε δ).faceCount = 3 ∧
      IsEmpty (CodeDrawing.Drawing (clasped ε δ))) ∧ ¬ AnyClasp := by
  have none : ∀ ε δ, IsEmpty (CodeDrawing.Drawing (clasped ε δ)) := fun ε δ =>
    ⟨fun G => new_not_planar ε δ (CodeFaces.isPlanar_of_drawing G)⟩
  refine ⟨fun ε δ => ⟨⟨circle_connected ε, (circle_edges ε).2.1, (circle_edges ε).2.2.2,
    corners_differ ε⟩, new_connected ε δ, new_faceCount ε δ, none ε δ⟩, fun H => ?_⟩
  obtain ⟨G⟩ := H 1 (circle true) circle_drawing (circle_connected true) (C 1) (C 3) true
    q_ne_p (q_ne_p' true)
  exact (none true true).false G

end Arche.Lessons.Knots.CodeFalseClasp
