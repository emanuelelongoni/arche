import Arche.Lessons.Rank.Minors

/-!
# Thirteen stones

Certificate for `x.ring.near.stones.solution`.  The theorem on minors that the prose cites is
`Arche.Lessons.Rank.Minors.minors`.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N1Near.Stones

open Matrix Module

/-- Whichever stone is taken away, the others fall into two groups `S`, `T` of equal weight, and
the sizes of the two groups have the property `size`. -/
def Divisible {n : ℕ} (size : ℕ → ℕ → Prop) (w : Fin n → ℝ) : Prop :=
  ∀ i, ∃ S T : Finset (Fin n), Disjoint S T ∧ S ∪ T = Finset.univ.erase i ∧
    size S.card T.card ∧ ∑ k ∈ S, w k = ∑ k ∈ T, w k

/-- The row of a division: `1` on `S`, `-1` on `T`, and `0` elsewhere. -/
def row {n : ℕ} (S T : Finset (Fin n)) (j : Fin n) : ℤ :=
  (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)

theorem row_sum {n : ℕ} (S T : Finset (Fin n)) (v : Fin n → ℝ) :
    ∑ j, (row S T j : ℝ) * v j = ∑ k ∈ S, v k - ∑ k ∈ T, v k := by
  simp [row, sub_mul, Finset.sum_sub_distrib, ite_mul]

/-- Step 2: modulo `2` a row is `0` at the place `i` and `1` elsewhere. -/
theorem row_mod {n : ℕ} {S T : Finset (Fin n)} {i : Fin n} (hd : Disjoint S T)
    (hu : S ∪ T = Finset.univ.erase i) (j : Fin n) :
    ((row S T j : ℤ) : ZMod 2) = 1 - (if i = j then 1 else 0) := by
  have mem : j ∈ S ∨ j ∈ T ↔ j ≠ i := by
    rw [← Finset.mem_union, hu, Finset.mem_erase]
    simp
  by_cases hS : j ∈ S
  · have hT := Finset.disjoint_left.mp hd hS
    have ne : i ≠ j := (mem.mp (Or.inl hS)).symm
    simp [row, hS, hT, ne]
  · by_cases hT : j ∈ T
    · have ne : i ≠ j := (mem.mp (Or.inr hT)).symm
      simp [row, hS, hT, ne]
    · have e : i = j := by
        by_contra h
        exact (mem.mpr (Ne.symm h)).elim hS hT
      simp [row, hS, hT, e]

/-- The matrix `J` with only ones. -/
def J : Matrix (Fin 12) (Fin 12) (ZMod 2) := fun _ _ => 1

/-- Step 2: `J² = 12 J`, so `(J - I)² = 12 J - 2 J + I`, and this is `I` modulo `2`. -/
theorem square : (J - 1) * (J - 1) = 1 := by
  have twelve : J * J = (12 : ZMod 2) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have expand : (J - 1) * (J - 1) = J * J - (2 : ZMod 2) • J + 1 := by
    rw [two_smul]
    noncomm_ring
  rw [expand, twelve, show (12 : ZMod 2) = 0 from rfl, show (2 : ZMod 2) = 0 from rfl]
  simp

/-- Step 2: a matrix of integers that is `J - I` modulo `2` has a determinant other than `0`. -/
theorem det_ne (B : Matrix (Fin 12) (Fin 12) ℤ) (h : B.map (Int.castRingHom (ZMod 2)) = J - 1) :
    B.det ≠ 0 := by
  intro h0
  have e : (Int.castRingHom (ZMod 2)) B.det = (J - 1).det := by
    rw [RingHom.map_det, ← h]
    rfl
  have one : (J - 1).det * (J - 1).det = 1 := by rw [← det_mul, square, det_one]
  rw [← e, h0, map_zero, zero_mul] at one
  exact zero_ne_one one

/-- Part (a). -/
theorem thirteen (w : Fin 13 → ℝ) (h : Divisible (fun a b => a = 6 ∧ b = 6) w) (i j : Fin 13) :
    w i = w j := by
  -- Step 1: the matrix `A`, and its two solutions `w` and `e`
  choose S T hd hu hc hw using h
  let A : Matrix (Fin 13) (Fin 13) ℤ := fun i => row (S i) (T i)
  let A' : Matrix (Fin 13) (Fin 13) ℝ := A.map (Int.castRingHom ℝ)
  let e : Fin 13 → ℝ := fun _ => 1
  have Aw : A' *ᵥ w = 0 := by
    ext i
    change ∑ j, (row (S i) (T i) j : ℝ) * w j = 0
    rw [row_sum, hw i, sub_self]
  have Ae : A' *ᵥ e = 0 := by
    ext i
    change ∑ j, (row (S i) (T i) j : ℝ) * e j = 0
    rw [row_sum]
    simp [e, (hc i).1, (hc i).2]
  -- Step 2: the part `B` with the first twelve rows and columns
  let B := A.submatrix (Fin.castSuccEmb (n := 12)) (Fin.castSuccEmb (n := 12))
  have hB : B.det ≠ 0 := by
    apply det_ne
    ext i j
    change ((row (S i.castSucc) (T i.castSucc) j.castSucc : ℤ) : ZMod 2) = _
    rw [row_mod (hd _) (hu _), Matrix.sub_apply, Matrix.one_apply]
    simp [J]
  -- Step 3: the rank is at least `12`, so the solutions form a space of dimension at most `1`
  have rank : 12 ≤ A'.rank := by
    refine (Arche.Lessons.Rank.Minors.minors A' 12).mp
      ⟨Fin.castSuccEmb, Fin.castSuccEmb, ?_⟩
    have image : (A'.submatrix (Fin.castSuccEmb (n := 12)) (Fin.castSuccEmb (n := 12))).det
        = Int.castRingHom ℝ B.det := (RingHom.map_det (Int.castRingHom ℝ) B).symm
    exact fun h => hB ((RingHom.injective_int (Int.castRingHom ℝ))
      ((image.symm.trans h).trans (map_zero _).symm))
  have dim : finrank ℝ (LinearMap.ker A'.mulVecLin) ≤ 1 := by
    have := A'.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_fin_fun] at this
    have r := A'.finrank_range_mulVecLin
    omega
  have e0 : (⟨e, Ae⟩ : LinearMap.ker A'.mulVecLin) ≠ 0 := fun h =>
    one_ne_zero (congrFun (congrArg Subtype.val h) 0)
  obtain ⟨c, hc⟩ := (finrank_le_one_iff.mp dim).elim fun v hv => by
    obtain ⟨a, ha⟩ := hv ⟨e, Ae⟩
    obtain ⟨b, hb⟩ := hv ⟨w, Aw⟩
    have a0 : a ≠ 0 := by
      rintro rfl
      exact e0 (by rw [← ha, zero_smul])
    exact (⟨b / a, by rw [← ha, ← hb, smul_smul, div_mul_cancel₀ _ a0]⟩ :
      ∃ c : ℝ, c • (⟨e, Ae⟩ : LinearMap.ker A'.mulVecLin) = ⟨w, Aw⟩)
  have val (k : Fin 13) : w k = c := by
    have := congrFun (congrArg Subtype.val hc) k
    simpa [e] using this.symm
  rw [val i, val j]

/-- The seven weights of part (b). -/
def odd : Fin 7 → ℝ := ![1, 3, 5, 7, 9, 11, 13]

/-- One group of the table in Step 4, by the places `0, …, 6` of the weights `1, 3, …, 13`. -/
def one : Fin 7 → Finset (Fin 7) :=
  ![{5, 6}, {0, 4, 6}, {4, 6}, {1, 2, 6}, {3, 6}, {0, 2, 6}, {3, 5}]

/-- The other group of the table. -/
def other : Fin 7 → Finset (Fin 7) :=
  ![{1, 2, 3, 4}, {2, 3, 5}, {0, 1, 3, 5}, {0, 4, 5}, {0, 1, 2, 5}, {1, 3, 4}, {0, 1, 2, 4}]

/-- Step 4: the table is a list of divisions. -/
theorem table (i : Fin 7) : Disjoint (one i) (other i) ∧
    one i ∪ other i = Finset.univ.erase i ∧ ∑ k ∈ one i, odd k = ∑ k ∈ other i, odd k := by
  refine ⟨by revert i; decide, by revert i; decide, ?_⟩
  let z : Fin 7 → ℕ := ![1, 3, 5, 7, 9, 11, 13]
  have cast (k : Fin 7) : odd k = (z k : ℝ) := by fin_cases k <;> simp [odd, z]
  have nat : ∑ k ∈ one i, z k = ∑ k ∈ other i, z k := by revert i; decide
  simp only [cast]
  exact_mod_cast nat

/-- **x.ring.near.stones.solution**: (a) thirteen stones; (b) seven stones, with the weights
`1, 3, …, 13`, for which equal sizes of the groups are not required. -/
theorem solution :
    (∀ w : Fin 13 → ℝ, (∀ i, 0 < w i) → Divisible (fun a b => a = 6 ∧ b = 6) w →
      ∀ i j, w i = w j) ∧
    (∀ i, 0 < odd i) ∧ Divisible (fun _ _ => True) odd ∧ ¬ ∀ i j, odd i = odd j := by
  refine ⟨fun w _ => thirteen w, fun i => ?_, fun i => ⟨one i, other i, (table i).1,
    (table i).2.1, trivial, (table i).2.2⟩, fun h => ?_⟩
  · fin_cases i <;> norm_num [odd]
  · have := h 0 1
    norm_num [odd] at this

end Arche.Lessons.Next.N1Near.Stones
