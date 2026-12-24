import Arche.Lessons.Constructions.Parallel

/-! Coordinates of the points that can be constructed with a ruler, `geo.constructions.coordinates`.
-/

noncomputable section
namespace Arche.Lessons.Constructions.Coordinates
open Ruler

variable {Γ S : Set Pt} {A B P Q d e q : Pt}

/-- The line through the constructed point `P` in the direction `d` can be used like a line through
two marked points: what can be constructed with any second point of this line can be constructed. -/
def Draw (Γ S : Set Pt) (P d : Pt) : Prop := Con Γ S P ∧ ∀ S', S ⊆ S' → ∀ q,
  (∀ R, R ≠ P → (∃ t : ℝ, R = P + t • d) → Con Γ (insert R S') q) → Con Γ S' q

theorem Draw.of_smul {c : ℝ} (h : Draw Γ S P (c • d)) : Draw Γ S P d :=
  ⟨h.1, fun S' s q k => h.2 S' s q fun R hR ⟨t, ht⟩ => k R hR ⟨t * c, by rw [ht, mul_smul]⟩⟩

theorem draw_two (hP : Con Γ S P) (hQ : Con Γ S Q) (h : P ≠ Q) : Draw Γ S P (Q - P) :=
  ⟨hP, fun S' s q k => (hQ.mono s).andThen (k Q h.symm ⟨1, by simp⟩)⟩

/-- The parallel to `AB` through any constructed point, also if the point is on `AB`. -/
theorem draw_parallel (h : A ≠ B) (hA : Con Γ S A) (hM : Con Γ S (midpoint ℝ A B))
    (hB : Con Γ S B) (hP : Con Γ S P) : Draw Γ S P (B - A) := by
  refine ⟨hP, fun S' s q k => ?_⟩
  by_cases on : P ∈ Line A B
  · obtain ⟨t, ht⟩ := param h on
    by_cases hPA : A = P
    · exact (hB.mono s).andThen (k B (hPA ▸ h.symm) ⟨1, by simp [← hPA]⟩)
    · exact (hA.mono s).andThen (k A hPA ⟨-t, by rw [ht]; module⟩)
  · refine hA.trans s ?_
    refine hM.trans (s.trans (Set.subset_insert _ _)) ?_
    refine hB.trans (s.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))) ?_
    refine hP.trans (s.trans ((Set.subset_insert _ _).trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))) ?_
    refine Parallel.parallel h on (by simp) (.inr (.inr (.inl rfl))) (by simp) (by simp)
      fun R hR ht => (k R hR ht).mono (Set.insert_subset_insert fun z hz => by simp [hz])

/-- Two lines that can be drawn meet in a point that can be constructed. -/
theorem Draw.meet (h : Draw Γ S P d) (k : Draw Γ S Q e) (ne : d.1 * e.2 ≠ d.2 * e.1) (t u : ℝ)
    (h1 : q = P + t • d) (h2 : q = Q + u • e) : Con Γ S q := by
  refine h.2 S le_rfl q fun R hR ⟨a, ha⟩ => k.2 _ (Set.subset_insert _ _) q fun T hT ⟨b, hb⟩ => ?_
  have s : S ⊆ insert T (insert R S) := fun z hz => by simp [hz]
  have a0 : a ≠ 0 := by rintro rfl; simp [ha] at hR
  have b0 : b ≠ 0 := by rintro rfl; simp [hb] at hT
  refine Con.meet (h.1.mono s) (.mem (by simp) : Con Γ _ R) (k.1.mono s) (.mem (by simp) : Con Γ _ T)
    hR.symm hT.symm (line_ne ?_) ?_ ?_
  · rw [ha, hb]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      add_sub_cancel_left]
    intro c
    exact ne (mul_left_cancel₀ (mul_ne_zero a0 b0) (by linear_combination c))
  · rw [ha, h1]; simp [Line]; ring
  · rw [hb, h2]; simp [Line]; ring

/-- A point of the drawn circle on a line that can be drawn can be constructed. -/
theorem Draw.round (h : Draw Γ S P d) (t : ℝ) (h1 : q = P + t • d) (hq : q ∈ Γ) : Con Γ S q := by
  refine h.2 S le_rfl q fun R hR ⟨a, ha⟩ => ?_
  refine (h.1.mono (Set.subset_insert _ _)).andThen
    (.round (a := P) (b := R) (by simp) (by simp) hR.symm ?_ hq (.mem (by simp)))
  rw [ha, h1]; simp [Line]; ring

/-- The five marked points of `geo.constructions.coordinates`. -/
def Five (S : Set Pt) : Prop :=
  (0, 0) ∈ S ∧ (1, 0) ∈ S ∧ (-1, 0) ∈ S ∧ (0, 1) ∈ S ∧ (0, -1) ∈ S

/-- The numbers `x` for which `(x, 0)` can be constructed. -/
def F (Γ S : Set Pt) : Set ℝ := {x | Con Γ S (x, 0)}

/-! ### Step 1: parallels to the axes and to `x + y = 0`, `x - y = 0` -/

section
variable (five : Five S)
include five

theorem hor (hP : Con Γ S P) : Draw Γ S P (1, 0) := by
  obtain ⟨o, a, a', -, -⟩ := five
  apply Draw.of_smul (c := 2)
  convert draw_parallel (A := (-1, 0)) (B := (1, 0)) (by norm_num) (.mem a')
    (.mem (by convert o using 1; simp [midpoint_eq_smul_add])) (.mem a) hP using 1
  ext <;> norm_num

theorem ver (hP : Con Γ S P) : Draw Γ S P (0, 1) := by
  obtain ⟨o, -, -, a, a'⟩ := five
  apply Draw.of_smul (c := 2)
  convert draw_parallel (A := (0, -1)) (B := (0, 1)) (by norm_num) (.mem a')
    (.mem (by convert o using 1; simp [midpoint_eq_smul_add])) (.mem a) hP using 1
  ext <;> norm_num

/-- The parallels to the axes through `(x, 0)` and `(0, y)` meet in `(x, y)`. -/
theorem corner {x y : ℝ} (hx : Con Γ S (x, 0)) (hy : Con Γ S (0, y)) : Con Γ S (x, y) :=
  (ver five hx).meet (hor five hy) (by norm_num) y x (by ext <;> simp) (by ext <;> simp)

theorem falling (hP : Con Γ S P) : Draw Γ S P (-1, 1) := by
  have ⟨o, a, _, b, _⟩ := five
  have c : Con Γ S (1, 1) := corner five (.mem a) (.mem b)
  have m : Con Γ S (midpoint ℝ (1, 0) (0, 1)) :=
    (draw_two (.mem o) c (by simp)).meet (draw_two (.mem a) (.mem b) (by simp))
      (by norm_num) (1 / 2) (1 / 2) (by ext <;> norm_num [midpoint_eq_smul_add])
      (by ext <;> norm_num [midpoint_eq_smul_add])
  convert draw_parallel (by norm_num) (.mem a) m (.mem b) hP using 1
  ext <;> norm_num

theorem rising (hP : Con Γ S P) : Draw Γ S P (1, 1) := by
  have ⟨o, _, a, b, _⟩ := five
  have c : Con Γ S (-1, 1) := corner five (.mem a) (.mem b)
  have m : Con Γ S (midpoint ℝ (-1, 0) (0, 1)) :=
    (draw_two (.mem o) c (by simp)).meet (draw_two (.mem a) (.mem b) (by simp))
      (by norm_num) (1 / 2) (1 / 2) (by ext <;> norm_num [midpoint_eq_smul_add])
      (by ext <;> norm_num [midpoint_eq_smul_add])
  convert draw_parallel (by norm_num) (.mem a) m (.mem b) hP using 1
  ext <;> norm_num

/-! ### Step 2: part (a) -/

theorem swap (y : ℝ) : Con Γ S (0, y) ↔ y ∈ F Γ S := by
  have ⟨o, _⟩ := five
  constructor <;> intro h
  · exact (falling five h).meet (hor five (.mem o)) (by norm_num) (-y) y (by ext <;> simp)
      (by ext <;> simp)
  · exact (falling five h).meet (ver five (.mem o)) (by norm_num) y y (by ext <;> simp)
      (by ext <;> simp)

theorem point_iff (x y : ℝ) : Con Γ S (x, y) ↔ x ∈ F Γ S ∧ y ∈ F Γ S := by
  have ⟨o, _⟩ := five
  constructor
  · intro h
    exact ⟨(ver five h).meet (hor five (.mem o)) (by norm_num) (-y) x (by ext <;> simp)
      (by ext <;> simp), (swap five y).mp ((hor five h).meet (ver five (.mem o)) (by norm_num)
        (-x) y (by ext <;> simp) (by ext <;> simp))⟩
  · rintro ⟨hx, hy⟩
    exact corner five hx ((swap five y).mpr hy)

/-! ### Step 3: sums and negatives -/

theorem add_mem {x y : ℝ} (hx : x ∈ F Γ S) (hy : y ∈ F Γ S) : x + y ∈ F Γ S := by
  have ⟨o, _⟩ := five
  exact (falling five ((point_iff five x y).mpr ⟨hx, hy⟩)).meet (hor five (.mem o)) (by norm_num)
    (-y) (x + y) (by ext <;> simp) (by ext <;> simp)

theorem neg_mem {x : ℝ} (hx : x ∈ F Γ S) : -x ∈ F Γ S := by
  have ⟨o, _⟩ := five
  exact (rising five ((swap five x).mpr hx)).meet (hor five (.mem o)) (by norm_num) (-x) (-x)
    (by ext <;> simp) (by ext <;> simp)

/-! ### Step 4: products and quotients -/

theorem zero_mem : (0 : ℝ) ∈ F Γ S := .mem five.1

theorem one_mem : (1 : ℝ) ∈ F Γ S := .mem five.2.1

theorem mul_mem {x y : ℝ} (hx : x ∈ F Γ S) (hy : y ∈ F Γ S) : x * y ∈ F Γ S := by
  by_cases h : x = 0
  · rw [h, zero_mul]; exact zero_mem five
  have p : Con Γ S (1, y) := (point_iff five _ _).mpr ⟨one_mem five, hy⟩
  have : Con Γ S (x, x * y) := (draw_two (.mem five.1) p (by simp)).meet (ver five hx)
    (by norm_num) x (x * y) (by ext <;> simp) (by ext <;> simp)
  exact ((point_iff five _ _).mp this).2

theorem inv_mem {x : ℝ} (hx : x ∈ F Γ S) : x⁻¹ ∈ F Γ S := by
  by_cases h : x = 0
  · rw [h, inv_zero]; exact zero_mem five
  have p : Con Γ S (x, 1) := (point_iff five _ _).mpr ⟨hx, one_mem five⟩
  have : Con Γ S (1, x⁻¹) := (draw_two (.mem five.1) p (by simp)).meet
    (ver five (.mem five.2.1)) (by simpa) x⁻¹ x⁻¹ (by ext <;> simp [h]) (by ext <;> simp)
  exact ((point_iff five _ _).mp this).2

/-- Part (b). -/
def field : Subfield ℝ where
  carrier := F Γ S
  zero_mem' := zero_mem five
  one_mem' := one_mem five
  add_mem' := add_mem five
  mul_mem' := mul_mem five
  neg_mem' := neg_mem five
  inv_mem' := fun _ => inv_mem five

end

/-! ### Step 5: square roots with the circle -/

theorem sqrt_mem (five : Five S) {t : ℝ} (ht : t ∈ F (Circ (0, 0) 1) S) (h0 : 0 ≤ t) :
    √t ∈ F (Circ (0, 0) 1) S := by
  let K : Subfield ℝ := field (Γ := Circ (0, 0) 1) five
  have ht' : t ∈ K := ht
  have n : 1 + t ≠ 0 := by positivity
  have hy : (1 - t) / (1 + t) ∈ K := K.div_mem (K.sub_mem K.one_mem ht') (K.add_mem K.one_mem ht')
  have hc : (2 * √t / (1 + t), (1 - t) / (1 + t)) ∈ Circ (0, 0) 1 := by
    simp only [Circ, Set.mem_ofPred_eq, sub_zero]
    field_simp
    linear_combination 4 * Real.sq_sqrt h0
  have p : Con (Circ (0, 0) 1) S (2 * √t / (1 + t), (1 - t) / (1 + t)) :=
    (hor five ((swap five _).mpr hy)).round (2 * √t / (1 + t)) (by ext <;> simp) hc
  have hx : 2 * √t / (1 + t) ∈ K := ((point_iff five _ _).mp p).1
  have : 2 * √t / (1 + t) * ((1 + t) / 2) ∈ K :=
    K.mul_mem hx (K.div_mem (K.add_mem K.one_mem ht') (ofNat_mem K 2))
  rwa [show 2 * √t / (1 + t) * ((1 + t) / 2) = √t by field_simp] at this

/-- `geo.constructions.coordinates.proof`. Parts (a) and (b) for every drawn set `Γ`, in particular
without a circle (`Γ = ∅`) and with any circle; part (c) for the unit circle. -/
theorem coordinates {S : Set Pt} (five : Five S) :
    (∀ Γ : Set Pt, (∀ x y : ℝ, Con Γ S (x, y) ↔ x ∈ F Γ S ∧ y ∈ F Γ S) ∧
      ∃ K : Subfield ℝ, (K : Set ℝ) = F Γ S) ∧
    ∀ t ∈ F (Circ (0, 0) 1) S, 0 ≤ t → √t ∈ F (Circ (0, 0) 1) S :=
  ⟨fun _ => ⟨point_iff five, field five, rfl⟩, fun _ => sqrt_mem five⟩

end Arche.Lessons.Constructions.Coordinates
