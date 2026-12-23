import Arche.Lessons.Constructions.Coordinates
import Arche.Lessons.Straightedge

/-! The theorem of Poncelet and Steiner, `geo.constructions.poncelet-steiner`. -/

noncomputable section
namespace Arche.Lessons.Constructions.PonceletSteiner
open Ruler Coordinates

/-- The circle around `c` through `d`. -/
def Round (c d : Pt) : Set Pt :=
  {x | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 = (d.1 - c.1) ^ 2 + (d.2 - c.2) ^ 2}

/-- The points that can be found from `D` with ruler and compass: the points of `D` and the common
points of two different figures, which are lines through two different known points and circles
around a known point through another one. A derivation, read from its leaves, is a list
`p₁, …, pₘ` as in the statement. -/
inductive Compass (D : Set Pt) : Pt → Prop
  | mem {p : Pt} : p ∈ D → Compass D p
  | lineLine {a b c d q : Pt} : Compass D a → Compass D b → Compass D c → Compass D d →
      a ≠ b → c ≠ d → Line a b ≠ Line c d → q ∈ Line a b → q ∈ Line c d → Compass D q
  | lineRound {a b c d q : Pt} : Compass D a → Compass D b → Compass D c → Compass D d →
      a ≠ b → c ≠ d → q ∈ Line a b → q ∈ Round c d → Compass D q
  | roundRound {a b c d q : Pt} : Compass D a → Compass D b → Compass D c → Compass D d →
      a ≠ b → c ≠ d → Round a b ≠ Round c d → q ∈ Round a b → q ∈ Round c d → Compass D q

/-! ### Step 2 in coordinates: all points have coordinates in the field `F` -/

theorem mem_field {S : Set Pt} (K : Straightedge.FieldR) (closed : Straightedge.Closed K)
    (hS : ∀ p ∈ S, p.1 ∈ K ∧ p.2 ∈ K) {p : Pt} (h : Compass S p) : p.1 ∈ K ∧ p.2 ∈ K := by
  have diff : ∀ {a b : Pt}, a ≠ b → a.1 ≠ b.1 ∨ a.2 ≠ b.2 := fun {a b} h => by
    by_contra! k; exact h (Prod.ext k.1 k.2)
  have onLine : ∀ {a b q : Pt}, q ∈ Line a b → Straightedge.L (a.2 - b.2) (b.1 - a.1)
      (-(a.2 - b.2) * a.1 - (b.1 - a.1) * a.2) q.1 q.2 := fun {a b q} h => by
    simp only [Line, Set.mem_ofPred_eq] at h
    unfold Straightedge.L; linear_combination h
  induction h with
  | mem h => exact hS _ h
  | @lineLine a b c d q _ _ _ _ ab cd ne h1 h2 a' b' c' d' =>
    refine (Straightedge.cross (Straightedge.join a'.1 a'.2 b'.1 b'.2 (diff ab)).1
      (Straightedge.join c'.1 c'.2 d'.1 d'.2 (diff cd)).1 ?_ (onLine h1) (onLine h2)).2.2
    exact fun h => ne (line_eq ab cd h1 h2 (by linear_combination h))
  | @lineRound a b c d q _ _ _ _ ab cd h1 h2 a' b' c' d' =>
    have j := Straightedge.join a'.1 a'.2 b'.1 b'.2 (diff ab)
    have s := Straightedge.swing c'.1 c'.2 d'.1 d'.2
    exact Straightedge.cut closed j.1 s.1 j.2.1 (onLine h1) ((s.2 _ _).mpr h2)
  | @roundRound a b c d q _ _ _ _ ab cd ne h1 h2 a' b' c' d' =>
    have s := Straightedge.swing a'.1 a'.2 b'.1 b'.2
    have t := Straightedge.swing c'.1 c'.2 d'.1 d'.2
    refine Straightedge.cancelCircles closed s.1 t.1 ?_ ((s.2 _ _).mpr h1) ((t.2 _ _).mpr h2)
    by_contra! k
    apply ne
    ext x
    refine (s.2 x.1 x.2).symm.trans (Iff.trans ?_ (t.2 x.1 x.2))
    rw [k.1, k.2.1, k.2.2]

/-- Step 2, if the four points `(±1, 0)` and `(0, ±1)` and the centre are marked. -/
theorem from_five {S : Set Pt} (five : Five S) {p : Pt} (h : Compass S p) :
    Con (Circ (0, 0) 1) S p := by
  let K : Straightedge.FieldR := (field (Γ := Circ (0, 0) 1) five).toIntermediateField
    (fun q => by simp)
  have closed : Straightedge.Closed K := by
    intro x hx
    have hs : |x| ∈ K := by rw [← Real.sqrt_sq_eq_abs]; exact sqrt_mem five hx (sq_nonneg x)
    rcases abs_choice x with e | e
    · rwa [e] at hs
    · rw [e] at hs; simpa using K.neg_mem hs
  exact (point_iff five p.1 p.2).mpr (mem_field K closed
    (fun q hq => (point_iff five q.1 q.2).mp (.mem hq)) h)

theorem Compass.mono {S T : Set Pt} (s : S ⊆ T) {p : Pt} (h : Compass S p) : Compass T p := by
  induction h with
  | mem h => exact .mem (s h)
  | lineLine _ _ _ _ ab cd ne h1 h2 a b c d => exact .lineLine a b c d ab cd ne h1 h2
  | lineRound _ _ _ _ ab cd h1 h2 a b c d => exact .lineRound a b c d ab cd h1 h2
  | roundRound _ _ _ _ ab cd ne h1 h2 a b c d => exact .roundRound a b c d ab cd ne h1 h2

/-- Step 1 and step 2 for the circle `x² + y² = 1` and the chosen point `A = (1, 0)`. -/
theorem standard {S : Set Pt} (hO : (0, 0) ∈ S) (hA : (1, 0) ∈ S) {p : Pt} (h : Compass S p) :
    Con (Circ (0, 0) 1) S p := by
  -- `B` is chosen freely in the open quadrant.
  have o : IsOpen {q : Pt | 0 < q.1 ∧ 0 < q.2} :=
    (isOpen_lt continuous_const continuous_fst).and (isOpen_lt continuous_const continuous_snd)
  refine .freeRound o ⟨(3 / 5, 4 / 5), by constructor <;> norm_num, by norm_num [Circ]⟩ ?_
  rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hB⟩
  dsimp only at hx hy
  have hB' : x ^ 2 + y ^ 2 = 1 := by simpa [Circ] using hB
  set T := insert (x, y) S
  have cB : Con (Circ (0, 0) 1) T (x, y) := .mem (by simp [T])
  have cO : Con (Circ (0, 0) 1) T (0, 0) := .mem (by simp [T, hO])
  have cA : Con (Circ (0, 0) 1) T (1, 0) := .mem (by simp [T, hA])
  have cA' : Con (Circ (0, 0) 1) T (-1, 0) :=
    (draw_two cO cA (by simp)).round (-1) (by ext <;> simp) (by simp [Circ])
  -- `C` on the parallel to `OA` through `B`, and `B'` on the line `OC`
  have cC : Con (Circ (0, 0) 1) T (-x, y) :=
    (draw_parallel (A := (-1, 0)) (B := (1, 0)) (by norm_num) cA'
      (by convert cO using 1; simp [midpoint_eq_smul_add]) cA cB).round (-x)
      (by ext <;> simp; ring) (by simpa [Circ] using hB')
  have cB' : Con (Circ (0, 0) 1) T (x, -y) :=
    (draw_two cO cC (by simp [hy.ne])).round (-1) (by ext <;> simp) (by simpa [Circ] using hB')
  -- the midpoint of `BB'` and the parallel to `BB'` through `O`
  have cN : Con (Circ (0, 0) 1) T (x, 0) :=
    (draw_two cB cB' (by simp; intro h; linarith)).meet (draw_two cO cA (by simp))
      (by simp; intro h; linarith) (1 / 2) x (by ext <;> simp; ring) (by ext <;> simp)
  have par := draw_parallel (A := (x, -y)) (B := (x, y)) (by simp; intro h; linarith) cB'
      (by convert cN using 1; simp [midpoint_eq_smul_add]; ring) cB cO
  have c1 : Con (Circ (0, 0) 1) T (0, 1) :=
    par.round (1 / (2 * y)) (by ext <;> simp; field_simp; norm_num) (by simp [Circ])
  have c2 : Con (Circ (0, 0) 1) T (0, -1) :=
    par.round (-1 / (2 * y)) (by ext <;> simp; field_simp; norm_num) (by simp [Circ])
  refine cA'.andThen ((c1.mono (Set.subset_insert _ _)).andThen
    ((c2.mono ((Set.subset_insert _ _).trans (Set.subset_insert _ _))).andThen ?_))
  refine from_five ⟨by simp [T, hO], by simp [T, hA], by simp, by simp, by simp⟩
    (h.mono fun z hz => by simp [T, hz])

/-! ### Reduction to the coordinates with `O = (0, 0)` and `A = (1, 0)` -/

/-- A homeomorphism that respects lines carries constructions to constructions. -/
theorem map_con (φ : Pt ≃ₜ Pt) (hL : ∀ a b, φ ⁻¹' Line (φ a) (φ b) = Line a b) {Γ S : Set Pt}
    {p : Pt} (h : Con Γ S p) : Con (φ '' Γ) (φ '' S) (φ p) := by
  have on {a b q : Pt} (h : q ∈ Line a b) : φ q ∈ Line (φ a) (φ b) := by
    rw [← hL] at h; exact h
  induction h with
  | mem h => exact .mem ⟨_, h, rfl⟩
  | @cross S p a b c d q ha hb hc hd ab cd ne h1 h2 _ ih =>
    rw [Set.image_insert_eq] at ih
    exact .cross ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩ ⟨_, hc, rfl⟩ ⟨_, hd, rfl⟩ (φ.injective.ne ab)
      (φ.injective.ne cd) (fun e => ne (by rw [← hL a b, ← hL c d, e])) (on h1) (on h2) ih
  | round ha hb ab h1 h2 _ ih =>
    rw [Set.image_insert_eq] at ih
    exact .round ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩ (φ.injective.ne ab) (on h1) ⟨_, h2, rfl⟩ ih
  | @free S p U o n _ ih =>
    refine .free (U := φ '' U) (φ.isOpenMap _ o) (n.image φ) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [← Set.image_insert_eq]; exact ih q hq
  | @freeRound S p U o n _ ih =>
    refine .freeRound (U := φ '' U) (φ.isOpenMap _ o) ?_ ?_ <;>
      rw [← Set.image_inter φ.injective]
    · exact n.image φ
    · rintro _ ⟨q, hq, rfl⟩
      rw [← Set.image_insert_eq]; exact ih q hq

theorem pull_compass (φ : Pt ≃ₜ Pt) (hL : ∀ a b, φ ⁻¹' Line (φ a) (φ b) = Line a b)
    (hR : ∀ a b, φ ⁻¹' Round (φ a) (φ b) = Round a b) {D : Set Pt} {p : Pt} (h : Compass D p) :
    Compass (φ ⁻¹' D) (φ.symm p) := by
  have L (a b : Pt) : Line (φ.symm a) (φ.symm b) = φ ⁻¹' Line a b := by rw [← hL]; simp
  have R (a b : Pt) : Round (φ.symm a) (φ.symm b) = φ ⁻¹' Round a b := by rw [← hR]; simp
  have inj := φ.surjective.preimage_injective
  have ne {a b : Pt} (h : a ≠ b) := φ.symm.injective.ne h
  induction h with
  | mem h => exact .mem (by simpa using h)
  | lineLine _ _ _ _ ab cd n h1 h2 a b c d =>
    exact .lineLine a b c d (ne ab) (ne cd) (by rw [L, L]; exact inj.ne n)
      (by rw [L]; simpa using h1) (by rw [L]; simpa using h2)
  | lineRound _ _ _ _ ab cd h1 h2 a b c d =>
    exact .lineRound a b c d (ne ab) (ne cd)
      (by rw [L]; simpa using h1) (by rw [R]; simpa using h2)
  | roundRound _ _ _ _ ab cd n h1 h2 a b c d =>
    exact .roundRound a b c d (ne ab) (ne cd) (by rw [R, R]; exact inj.ne n)
      (by rw [R]; simpa using h1) (by rw [R]; simpa using h2)

/-- The coordinates in which `O` is the origin and `O + V` is `(1, 0)`. -/
def similarity (O V : Pt) (hV : V.1 ^ 2 + V.2 ^ 2 ≠ 0) : Pt ≃ₜ Pt where
  toFun p := (O.1 + p.1 * V.1 - p.2 * V.2, O.2 + p.1 * V.2 + p.2 * V.1)
  invFun q := (((q.1 - O.1) * V.1 + (q.2 - O.2) * V.2) / (V.1 ^ 2 + V.2 ^ 2),
    ((q.2 - O.2) * V.1 - (q.1 - O.1) * V.2) / (V.1 ^ 2 + V.2 ^ 2))
  left_inv p := by ext <;> dsimp only <;> rw [div_eq_iff hV] <;> ring
  right_inv q := by ext <;> dsimp only <;> field_simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `geo.constructions.poncelet-steiner.proof`. The set `D` may even be infinite. -/
theorem poncelet_steiner {O : Pt} {r : ℝ} (hr : 0 < r) {D : Set Pt} (hO : O ∈ D) {p : Pt}
    (h : Compass D p) : Con (Circ O r) D p := by
  -- The point `A` of the circle is chosen freely.
  refine .freeRound isOpen_univ ⟨(O.1 + r, O.2), trivial, by simp [Circ]⟩ ?_
  rintro A ⟨-, hA⟩
  obtain ⟨V, rfl⟩ : ∃ V, A = O + V := ⟨A - O, by simp⟩
  have hn : V.1 ^ 2 + V.2 ^ 2 = r ^ 2 := by simpa [Circ] using hA
  have hV : V.1 ^ 2 + V.2 ^ 2 ≠ 0 := by rw [hn]; positivity
  let φ := similarity O V hV
  have φ1 (p : Pt) : (φ p).1 = O.1 + p.1 * V.1 - p.2 * V.2 := rfl
  have φ2 (p : Pt) : (φ p).2 = O.2 + p.1 * V.2 + p.2 * V.1 := rfl
  have hL (a b : Pt) : φ ⁻¹' Line (φ a) (φ b) = Line a b := by
    ext x
    simp only [Line, Set.mem_preimage, Set.mem_ofPred_eq, φ1, φ2]
    constructor <;> intro h
    · apply mul_left_cancel₀ hV; linear_combination h
    · linear_combination (V.1 ^ 2 + V.2 ^ 2) * h
  have hR (a b : Pt) : φ ⁻¹' Round (φ a) (φ b) = Round a b := by
    ext x
    simp only [Round, Set.mem_preimage, Set.mem_ofPred_eq, φ1, φ2]
    constructor <;> intro h
    · apply mul_left_cancel₀ hV; linear_combination h
    · linear_combination (V.1 ^ 2 + V.2 ^ 2) * h
  have hΓ : φ ⁻¹' Circ O r = Circ (0, 0) 1 := by
    ext x
    simp only [Circ, Set.mem_preimage, Set.mem_ofPred_eq, φ1, φ2, ← hn]
    constructor <;> intro h
    · apply mul_left_cancel₀ hV; linear_combination h
    · linear_combination (V.1 ^ 2 + V.2 ^ 2) * h
  have o0 : φ (0, 0) = O := Prod.ext (by simp [φ1]) (by simp [φ2])
  have a0 : φ (1, 0) = O + V := Prod.ext (by simp [φ1]) (by simp [φ2])
  have main := map_con φ hL (standard (S := φ ⁻¹' insert (O + V) D)
    (by rw [Set.mem_preimage, o0]; exact .inr hO) (by rw [Set.mem_preimage, a0]; exact .inl rfl)
    (pull_compass φ hL hR (h.mono (Set.subset_insert _ _))))
  rwa [← hΓ, Set.image_preimage_eq _ φ.surjective, Set.image_preimage_eq _ φ.surjective,
    φ.apply_symm_apply] at main

end Arche.Lessons.Constructions.PonceletSteiner
