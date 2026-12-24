import Arche.Lessons.GeoPlane.Reflect

/-! The `2m` triangles around a corner with the angle `π/m`. -/

noncomputable section
namespace Arche.Lessons.GeoPlane.Reflect
open Set Real

universe u
variable {X : Type u} [MetricSpace X] {M : CoxeterMatrix (Fin 3)} (D : Data X M) {i j : Fin 3}

/-- The group that belongs to the corner between the sides `i` and `j`. -/
def Data.at (i j : Fin 3) : Subgroup (X ≃ᵢ X) := Subgroup.closure {D.s i, D.s j}

lemma Data.at_comm (i j : Fin 3) : D.at i j = D.at j i := by rw [Data.at, Data.at, pair_comm]

lemma Data.pair (h : i ≠ j) : Dihedral.Pair toPerm (D.s i) (D.s j) (D.φ i) (D.φ j) (M i j) where
  two := D.two i j h
  aa := IsometryEquiv.ext fun x => D.invol i x
  bb := IsometryEquiv.ext fun x => D.invol j x
  φa := D.neg i
  ψa := D.mix i j h
  φb x := by have := D.mix j i (Ne.symm h) x; rwa [M.symmetric] at this
  ψb := D.neg j
  rel := D.rel i j

/-- The powers of the rotation, and their products with a reflection. -/
def Data.word (i j : Fin 3) (q : Fin (M i j) × Bool) : X ≃ᵢ X :=
  if q.2 then (D.s j * D.s i)^(q.1:ℕ) * D.s i else (D.s j * D.s i)^(q.1:ℕ)

lemma Data.word_mem (i j : Fin 3) (q : Fin (M i j) × Bool) : D.word i j q ∈ D.at i j := by
  have ma : D.s i ∈ D.at i j := Subgroup.subset_closure (by simp)
  have mb : D.s j ∈ D.at i j := Subgroup.subset_closure (by simp)
  unfold Data.word; split_ifs
  · exact mul_mem (pow_mem (mul_mem mb ma) _) ma
  · exact pow_mem (mul_mem mb ma) _

/-- Different words give different maps, since they carry an inner point into different
directions. -/
lemma Data.word_inj (h : i ≠ j) : Function.Injective (D.word i j) := by
  have P := D.pair h
  set m := M i j
  obtain ⟨p, hp⟩ := D.inner
  obtain ⟨p0, p1, hs⟩ := P.range
  obtain ⟨R, t, R0, t0, t1, hpol⟩ := Dihedral.polar_sector p0 p1 (hp i).le (hp j).le
    fun k => (hp i).ne' k.1
  have t0 : 0 < t := lt_of_le_of_ne t0 fun k => by
    have := hpol.1; rw [← k, sin_zero, mul_zero] at this; exact (hp i).ne' this
  have t1 : t < π/m := lt_of_le_of_ne t1 fun k => by
    have := hpol.2; rw [k, sub_self, sin_zero, mul_zero] at this; exact (hp j).ne' this
  have m0 : (0:ℝ) < m := by have : 2 ≤ m := P.two; positivity
  have mθ : 2*π = 2*(π/m)*m := by field_simp
  have dir : ∀ q, Dihedral.Polar (π/m) R ((if q.2 then -t else t) + 2*(π/m)*(q.1:ℕ))
      (D.φ i (D.word i j q p)) (D.φ j (D.word i j q p)) := by
    rintro ⟨k, e⟩
    cases e
    · have := P.turn hpol k
      rw [zpow_natCast, Int.cast_natCast] at this
      exact this
    · have := P.turn (P.turn_a hpol) k
      rw [zpow_natCast, Int.cast_natCast, ← Dihedral.mul_app] at this
      exact this
  rintro ⟨k, e⟩ ⟨k', e'⟩ eq
  have d := dir ⟨k, e⟩
  rw [eq] at d
  obtain ⟨n, hn⟩ := Dihedral.polar_unique hs R0 R0 d (dir ⟨k', e'⟩)
  have b1 := k.2
  have b2 := k'.2
  have same : (k':ℤ) - k = m*n → k = k' := fun hh => by
    have n0 : n = 0 := by
      rcases lt_trichotomy n 0 with h | h | h
      · nlinarith
      · exact h
      · nlinarith
    rw [n0, mul_zero] at hh
    exact Fin.ext (by omega)
  have no : ∀ z : ℤ, t ≠ (π/m) * z := fun z hz => by
    have u : 0 < (z:ℝ) := pos_of_mul_pos_right (hz ▸ t0) p0.le
    have v : (z:ℝ) < 1 := by
      rw [hz] at t1; exact (mul_lt_iff_lt_one_right p0).mp t1
    have u : 0 < z := by exact_mod_cast u
    have v : z < 1 := by exact_mod_cast v
    omega
  have eqk : ((k':ℕ):ℝ) - (k:ℕ) = m*n → k = k' := fun h => same (by exact_mod_cast h)
  rw [mθ] at hn
  cases e <;> cases e' <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hn
  · rw [eqk (mul_left_cancel₀ (by positivity : 2*(π/m) ≠ 0) (by linarith))]
  · refine absurd ?_ (no ((k':ℕ) - (k:ℕ) - m*n))
    push_cast; linarith
  · refine absurd ?_ (no ((k:ℕ) - (k':ℕ) + m*n))
    push_cast; linarith
  · rw [eqk (mul_left_cancel₀ (by positivity : 2*(π/m) ≠ 0) (by linarith))]

/-- `2m` triangles lie around the corner. -/
theorem Data.at_card (h : i ≠ j) : Nat.card (D.at i j) = 2 * M i j := by
  have b : Function.Bijective (fun q => (⟨D.word i j q, D.word_mem i j q⟩ : D.at i j)) := by
    refine ⟨fun q q' e => D.word_inj h (congrArg Subtype.val e), fun ⟨u, hu⟩ => ?_⟩
    obtain ⟨k, hk, w | w⟩ := (D.pair h).words hu
    · exact ⟨(⟨k, hk⟩, false), Subtype.ext w.symm⟩
    · exact ⟨(⟨k, hk⟩, true), Subtype.ext w.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ b), Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- The group of the corner is the stabiliser of the corner. -/
theorem Data.at_stab [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {l : Fin 3} (cs : ∀ k, k = i ∨ k = j ∨ k = l)
    {P : X} (hi : D.φ i P = 0) (hj : D.φ j P = 0) (hl : 0 < D.φ l P) (g : X ≃ᵢ X) :
    g ∈ D.at i j ↔ g ∈ D.group ∧ g P = P := by
  have hP : P ∈ D.tri := fun k => by
    rcases cs k with rfl | rfl | rfl
    · exact hi.ge
    · exact hj.ge
    · exact hl.le
  constructor
  · intro h
    refine ⟨Subgroup.closure_mono (by rintro x (rfl | rfl) <;> exact ⟨_, rfl⟩) h, ?_⟩
    induction h using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact D.fix _ _ hi
      · exact D.fix _ _ hj
    | one => rfl
    | mul x y _ _ hx hy => change x (y P) = P; rw [hy, hx]
    | inv x _ hx => nth_rw 1 [← hx]; exact x.symm_apply_apply P
  · rintro ⟨hg, e⟩
    have := ((poincare D).2.1 1 (one_mem _) g hg P hP P hP e.symm).2
    rw [inv_one, one_mul] at this
    refine Subgroup.closure_mono ?_ this
    rintro _ ⟨k, hk, rfl⟩
    rcases cs k with rfl | rfl | rfl
    · simp
    · simp
    · exact absurd hk hl.ne'

end Arche.Lessons.GeoPlane.Reflect
