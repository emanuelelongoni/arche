import Arche.Lessons.Braids.PolynomialSymmetry
import Arche.Lessons.Braids.LinkGroup

/-! # Closed braids with two strands -/

namespace Arche.Lessons.Braids.TwoStrands
open LaurentPolynomial Matrix Burau Reverse LinkGroupDef PolynomialSymmetry

/-- The generator `σ_1` of `B_2`. -/
abbrev s1 : Braid 2 := σ (n := 2) 0

/-! ### The polynomial -/

/-- The reduced Burau matrix of `σ_1` is the number `-t`. -/
lemma reduced (q : Q 2) : Bbar 2 s1 q = (-T 1 : Λ) • q := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Bbar_mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_span_singleton]
  refine ⟨w 1 + T 1 * w 0, ?_⟩
  funext a
  have e0 : lo (n := 2) 0 = 0 := rfl
  have e1 : hi (n := 2) 0 = 1 := rfl
  rw [Pi.sub_apply, B_σ, mat_vec, e0, e1]
  fin_cases a <;> simp; ring

/-- `(1 + t) P_β = 1 - (-t)^e` for every braid with two strands. -/
lemma P_two (b : Braid (1 + 1)) : (1 + T 1) * P b = 1 - ((PolynomialSymmetry.mt ^ e b : Λˣ) : Λ) := by
  have g : geom (1 + 1) = 1 + T 1 := by simp [geom, Finset.sum_range_succ]
  rw [← g, ← red_P, ← det_red_B, det_unique, det_unique]
  simp

lemma P_pow (m : ℕ) : P (m := 1) (s1 ^ m) = ∑ i ∈ Finset.range m, (-T 1 : Λ) ^ i := by
  have h := P_two (s1 ^ m)
  rw [e_pow, e_σ, mul_one, zpow_natCast, Units.val_pow_eq_pow_val] at h
  have g : (1 + T 1 : Λ) * ∑ i ∈ Finset.range m, (-T 1 : Λ) ^ i = 1 - (-T 1) ^ m := by
    have := mul_neg_geom_sum (-T 1 : Λ) m
    rwa [sub_neg_eq_add] at this
  have ne : (1 + T 1 : Λ) ≠ 0 := by
    have := geom_ne_zero (m := 1)
    simpa [geom, Finset.sum_range_succ] using this
  exact mul_left_cancel₀ ne (h.trans g.symm)

/-! ### The group -/

/-- The element `c = x_1 x_2`. -/
def c : FreeGroup (Fin 2) := .of 0 * .of 1

lemma s1_x0 : act 2 s1 (.of 0) = .of 1 := by
  rw [act_σ, ← X_val, sAut_X]; simp [X]

lemma s1_x1 : act 2 s1 (.of 1) = (.of 1)⁻¹ * .of 0 * .of 1 := by
  rw [act_σ, ← X_val, sAut_X]; simp [X]

lemma s1_c : act 2 s1 c = c := by rw [c, map_mul, s1_x0, s1_x1]; group

/-- `σ_1²` is the conjugation with `c`. -/
lemma sq_act (w : FreeGroup (Fin 2)) : act 2 (s1 ^ 2) w = c⁻¹ * w * c := by
  have x0 : act 2 (s1 ^ 2) (.of 0) = c⁻¹ * .of 0 * c := by
    rw [pow_two, map_mul, MulAut.mul_apply, s1_x0, s1_x1, c]; group
  have hc : act 2 (s1 ^ 2) c = c := by rw [pow_two, map_mul, MulAut.mul_apply, s1_c, s1_c]
  have : (act 2 (s1 ^ 2)).toMonoidHom = (MulAut.conj c⁻¹).toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun i => ?_
    change act 2 (s1 ^ 2) (.of i) = c⁻¹ * .of i * c⁻¹⁻¹
    rw [inv_inv]
    fin_cases i
    · exact x0
    · have e : (.of 1 : FreeGroup (Fin 2)) = (.of 0)⁻¹ * c := by rw [c]; group
      change act 2 (s1 ^ 2) (.of 1) = c⁻¹ * .of 1 * c
      rw [e, map_mul, map_inv, x0, hc]; group
  have := DFunLike.congr_fun this w
  simpa using this

lemma even_act (k : ℕ) (w : FreeGroup (Fin 2)) :
    act 2 (s1 ^ (2 * k)) w = (c ^ k)⁻¹ * w * c ^ k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    rw [mul_add, mul_one, pow_add, map_mul, MulAut.mul_apply, sq_act, ih, pow_succ]
    group

/-- `x y⁻¹` for a relation `x = y`. -/
def rel (x y : FreeGroup (Fin 2)) : Set (FreeGroup (Fin 2)) := {x * y⁻¹}

/-- Equal normal closures give the same group. -/
def presEquiv {α : Type} {r r' : Set (FreeGroup α)}
    (h : Subgroup.normalClosure r = Subgroup.normalClosure r') :
    PresentedGroup r ≃* PresentedGroup r' := QuotientGroup.quotientMulEquivOfEq h

/-- By part (b) of `grp.braids.link-group` the relation for `x_1` is enough, and it can be conjugated. -/
lemma one_relation (b : Braid 2) (g y : FreeGroup (Fin 2)) (h : g * relator b 0 * g⁻¹ = y) :
    Subgroup.normalClosure (rels b) = Subgroup.normalClosure {y} := by
  rw [← ((LinkGroup.link_group 2).2.2 b 1).2]
  have e : relator b '' {i | i ≠ 1} = {relator b 0} := by
    have : {i : Fin 2 | i ≠ 1} = {0} := by ext i; fin_cases i <;> simp
    rw [this, Set.image_singleton]
  rw [e]
  apply le_antisymm <;> refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
  · have : relator b 0 = g⁻¹ * y * g⁻¹⁻¹ := by rw [← h]; group
    rw [this]
    exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure rfl) _
  · rw [← h]
    exact Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure rfl) _

/-- The two sides of a relation can be exchanged. -/
lemma rel_symm (y z : FreeGroup (Fin 2)) :
    Subgroup.normalClosure (rel y z) = Subgroup.normalClosure (rel z y) := by
  have : ∀ y z : FreeGroup (Fin 2),
      Subgroup.normalClosure (rel y z) ≤ Subgroup.normalClosure (rel z y) := fun y z => by
    refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
    have h : y * z⁻¹ = (z * y⁻¹)⁻¹ := by group
    rw [h]
    exact inv_mem (Subgroup.subset_normalClosure rfl)
  exact le_antisymm (this y z) (this z y)

lemma even_closure (k : ℕ) : Subgroup.normalClosure (rels (s1 ^ (2 * k))) =
    Subgroup.normalClosure (rel (c ^ k * .of 0) (.of 0 * c ^ k)) :=
  one_relation _ (c ^ k) _ (by rw [relator, even_act]; group)

lemma odd_closure (k : ℕ) : Subgroup.normalClosure (rels (s1 ^ (2 * k + 1))) =
    Subgroup.normalClosure (rel (c ^ k * .of 0) (.of 1 * c ^ k)) :=
  one_relation _ (c ^ k) _ (by
    rw [relator, pow_succ, map_mul, MulAut.mul_apply, s1_x0, even_act]; group)

/-- For `m = 2` the two generators commute. -/
lemma hopf_comm : x (s1 ^ 2) 0 * x (s1 ^ 2) 1 = x (s1 ^ 2) 1 * x (s1 ^ 2) 0 := by
  have := relation (s1 ^ 2) 0
  rw [sq_act, c] at this
  simp only [map_mul, map_inv, proj_of] at this
  generalize x (s1 ^ 2) 0 = a at *
  generalize x (s1 ^ 2) 1 = d at *
  have h : d⁻¹ * a * d = a :=
    Eq.trans (by group) this
  calc a * d = d * (d⁻¹ * a * d) := by group
    _ = _ := by rw [h]

/-- The homomorphism to `ℤ²` that sends `x_1` and `x_2` to the two basis elements. -/
def ab : FreeGroup (Fin 2) →* Multiplicative ℤ × Multiplicative ℤ :=
  FreeGroup.lift ![(.ofAdd 1, 1), (1, .ofAdd 1)]

lemma ab_rel (i : Fin 2) : ab (act 2 (s1 ^ 2) (.of i)) = ab (.of i) := by
  rw [sq_act, map_mul, map_mul, map_inv, mul_comm (ab c)⁻¹, inv_mul_cancel_right]

/-- The group of the Hopf link is `ℤ²`. -/
def hopf : G (s1 ^ 2) ≃* Multiplicative ℤ × Multiplicative ℤ :=
  (LinkGroupDef.lift (s1 ^ 2) ab ab_rel).toMulEquiv
  ((zpowersHom _ (x (s1 ^ 2) 0)).noncommCoprod (zpowersHom _ (x (s1 ^ 2) 1)) fun a b => by
    simp only [zpowersHom_apply]
    exact (show Commute _ _ from hopf_comm).zpow_zpow _ _)
  (LinkGroupDef.hom_ext fun i => by
    fin_cases i <;> simp [ab, MonoidHom.noncommCoprod_apply])
  (by
    apply MonoidHom.ext; rintro ⟨a, b⟩
    simp only [MonoidHom.comp_apply, MonoidHom.noncommCoprod_apply, zpowersHom_apply, map_mul,
      map_zpow, lift_x, ab, FreeGroup.lift_apply_of]
    ext <;> simp [← ofAdd_zsmul])

/-- The permutation of `σ_1^m`. -/
lemma cycle_iff (m : ℕ) : (p 2 (s1 ^ m)).IsCycleOn Set.univ ↔ Odd m := by
  have sw : p 2 s1 = Equiv.swap 0 1 := p_σ _
  constructor
  · intro h
    by_contra hm
    obtain ⟨k, rfl⟩ := (Nat.not_odd_iff_even.1 hm).two_dvd
    have : p 2 (s1 ^ (2 * k)) = 1 := by rw [pow_mul, map_pow, map_pow, sw]; simp [pow_two]
    rw [this] at h
    obtain ⟨j, hj⟩ := h.2 (Set.mem_univ 0) (Set.mem_univ 1)
    simp at hj
  · rintro ⟨k, rfl⟩
    have : p 2 (s1 ^ (2 * k + 1)) = Equiv.swap 0 1 := by
      rw [pow_succ, pow_mul, map_mul, map_pow, map_pow, sw]; simp [pow_two]
    rw [this]
    refine ⟨Set.bijOn_univ.2 (Equiv.bijective _), fun a _ b _ => ?_⟩
    by_cases hab : a = b
    · rw [hab]
    · refine ⟨1, ?_⟩
      rw [zpow_one]
      fin_cases a <;> fin_cases b <;> simp_all

/-- `grp.braids.eg-two-strands`. -/
theorem two_strands :
    -- the number of components: one for odd `m`; for even `m` the two strands close up separately
    (∀ m : ℕ, ((p 2 (s1 ^ m)).IsCycleOn Set.univ ↔ Odd m) ∧ (Even m → p 2 (s1 ^ m) = 1)) ∧
    -- the polynomial
    (∀ q : Q 2, Bbar 2 s1 q = (-T 1 : Λ) • q) ∧
    (∀ m : ℕ, (1 + T 1) * P (m := 1) (s1 ^ m) = 1 - (-T 1 : Λ) ^ m ∧
      P (m := 1) (s1 ^ m) = ∑ i ∈ Finset.range m, (-T 1 : Λ) ^ i ∧
      ev 1 (P (m := 1) (s1 ^ m)) = if Odd m then 1 else 0) ∧
    -- the action
    (act 2 s1 c = c ∧ ∀ (k : ℕ) (w : FreeGroup (Fin 2)),
      act 2 (s1 ^ (2 * k)) w = (c ^ k)⁻¹ * w * c ^ k) ∧
    -- the group, with one relation
    (∀ k : ℕ, ∃ f : G (s1 ^ (2 * k)) ≃* PresentedGroup (rel (c ^ k * .of 0) (.of 0 * c ^ k)),
      ∀ i, f (x _ i) = .of i) ∧
    (∀ k : ℕ, ∃ f : G (s1 ^ (2 * k + 1)) ≃* PresentedGroup (rel (c ^ k * .of 0) (.of 1 * c ^ k)),
      ∀ i, f (x _ i) = .of i) ∧
    -- `m = 2`
    (Subgroup.normalClosure (rels (s1 ^ 2)) =
        Subgroup.normalClosure (rel (.of 0 * .of 1) (.of 1 * .of 0)) ∧
      ∃ f : G (s1 ^ 2) ≃* Multiplicative ℤ × Multiplicative ℤ,
        f (x _ 0) = (.ofAdd 1, 1) ∧ f (x _ 1) = (1, .ofAdd 1)) ∧
    -- `m = 3`
    ∃ f : G (s1 ^ 3) ≃* PresentedGroup (rel (.of 0 * .of 1 * .of 0) (.of 1 * .of 0 * .of 1)),
      ∀ i, f (x _ i) = .of i := by
  refine ⟨fun m => ⟨cycle_iff m, fun hm => ?_⟩, reduced, fun m => ⟨?_, P_pow m, ?_⟩,
    ⟨s1_c, even_act⟩, fun k => ⟨presEquiv (even_closure k), fun i => rfl⟩,
    fun k => ⟨presEquiv (odd_closure k), fun i => rfl⟩,
    ⟨(one_relation _ (.of 1) _ (by rw [relator, sq_act, c]; group)).trans (rel_symm _ _), hopf, ?_, ?_⟩,
    ⟨presEquiv ((odd_closure 1).trans (by rw [pow_one, c, ← mul_assoc (FreeGroup.of (1 : Fin 2)) (.of 0) (.of 1)])), fun i => rfl⟩⟩
  · obtain ⟨k, rfl⟩ := hm.two_dvd
    have sw : p 2 s1 = Equiv.swap 0 1 := p_σ _
    rw [pow_mul, map_pow, map_pow, sw]; simp [pow_two]
  · rw [P_two, e_pow, e_σ, mul_one, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  · split_ifs with h
    · exact (polynomial_symmetry 1 _).2.2.1 ((cycle_iff m).2 h)
    · exact (polynomial_symmetry 1 _).2.2.2.1 fun k => h ((cycle_iff m).1 k)
  · change LinkGroupDef.lift (s1 ^ 2) ab ab_rel (x _ 0) = _; rw [lift_x]; simp [ab]
  · change LinkGroupDef.lift (s1 ^ 2) ab ab_rel (x _ 1) = _; rw [lift_x]; simp [ab]

end Arche.Lessons.Braids.TwoStrands
