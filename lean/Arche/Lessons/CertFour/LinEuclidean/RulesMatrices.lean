import Arche.Lessons.CertFour.LinEuclidean.FollowBasis

namespace Arche.Lessons.CertFour.LinEuclidean.RulesMatrices
open Shared FollowBasis Matrix

/-- (R1), by the addition formulas. -/
lemma r1 (a b : ℝ) : Rot a * Rot b = Rot (a + b) := by
  rw [Rot, Rot, Rot, Real.cos_add, Real.sin_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- (R2), by the subtraction formulas. -/
lemma r2 (p q : ℝ) : Ref p * Ref q = Rot (2 * (p - q)) := by
  rw [Ref, Ref, Rot, mul_sub, Real.cos_sub, Real.sin_sub]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- (R3) for `p = 0`: multiplying by `diag(1, -1)` on both sides changes the off-diagonal signs. -/
lemma r3_zero (t : ℝ) : Ref 0 * Rot t * Ref 0 = Rot (-t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ref, Rot, Matrix.mul_apply, Fin.sum_univ_two]

lemma ref_eq (p : ℝ) : Ref p = Rot (2 * p) * Ref 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ref, Rot, Matrix.mul_apply, Fin.sum_univ_two]

lemma r3 (p t : ℝ) : Ref p * Rot t * Ref p = Rot (-t) := by
  calc Ref p * Rot t * Ref p = Rot (2 * p) * (Ref 0 * (Rot t * Rot (2 * p)) * Ref 0) := by
        rw [ref_eq p]; simp only [Matrix.mul_assoc]
    _ = Rot (2 * p) * Rot (-(t + 2 * p)) := by rw [r1, r3_zero]
    _ = Rot (-t) := by rw [r1]; congr 1; ring

theorem rules : CompositionRules :=
  ⟨fun a b => by rw [← act_mul, r1], fun p q => by rw [← act_mul, r2],
    fun p t => by rw [← act_mul, ← act_mul, ← Matrix.mul_assoc, r3]⟩

/-- An element of `O₂`, as a permutation of the plane: it has an inverse by part 4 of the theorem on `O₂`. -/
noncomputable def toOrth (s : Plane → Plane) (hs : s ∈ O2) : orth :=
  ⟨Equiv.ofBijective s (bijective_of hs), hs⟩

lemma coe_toOrth (s : Plane → Plane) (hs : s ∈ O2) : ⇑(toOrth s hs).1 = s := rfl

noncomputable def rot (θ : ℝ) : orth := toOrth _ (act_mem (rot_cols θ))
noncomputable def ref (φ : ℝ) : orth := toOrth _ (act_mem (ref_cols φ))

lemma coe_rot (θ : ℝ) : ⇑(rot θ).1 = act (Rot θ) := rfl
lemma coe_ref (φ : ℝ) : ⇑(ref φ).1 = act (Ref φ) := rfl

lemma orth_ext {g h : orth} (e : ⇑g.1 = ⇑h.1) : g = h := Subtype.ext (DFunLike.coe_injective e)

lemma rot_mul (a b : ℝ) : rot a * rot b = rot (a + b) := orth_ext (rules.1 a b)
lemma ref_mul (p q : ℝ) : ref p * ref q = rot (2 * (p - q)) := orth_ext (rules.2.1 p q)
lemma ref_rot_ref (p t : ℝ) : ref p * rot t * ref p = rot (-t) := orth_ext (rules.2.2 p t)
lemma rot_zero : rot 0 = 1 := orth_ext (by
  rw [coe_rot, show Rot 0 = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [Rot], act_one]; rfl)
lemma rot_neg (θ : ℝ) : (rot θ)⁻¹ = rot (-θ) := by
  rw [inv_eq_iff_mul_eq_one, rot_mul, add_neg_cancel, rot_zero]
lemma ref_sq (p : ℝ) : ref p * ref p = 1 := by
  rw [ref_mul, sub_self, mul_zero, rot_zero]

lemma orth_cases (g : orth) : (∃ θ, g = rot θ) ∨ ∃ φ, g = ref φ :=
  (part1 g.2).imp (fun ⟨θ, h⟩ => ⟨θ, orth_ext h⟩) (fun ⟨φ, h⟩ => ⟨φ, orth_ext h⟩)

lemma rot_ne (θ φ : ℝ) : rot θ ≠ ref φ := fun h =>
  rot_ne_ref θ φ (act_injective (congrArg (fun g : orth => ⇑g.1) h))

/-- The subgroup `SO₂` of `O₂`; closed under composition by (R1). -/
def so2 : Subgroup orth where
  carrier := {g | ⇑g.1 ∈ SO2}
  one_mem' := ⟨0, congrArg (fun g : orth => ⇑g.1) rot_zero⟩
  mul_mem' := by
    rintro f g ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    change act (Rot (a + b)) = ⇑f.1 ∘ ⇑g.1
    rw [← ha, ← hb, rules.1]
  inv_mem' := by
    rintro f ⟨a, ha⟩
    have : f = rot a := orth_ext ha.symm
    exact ⟨-a, by rw [this, rot_neg]; rfl⟩

lemma mem_so2 {g : orth} : g ∈ so2 ↔ ∃ θ, g = rot θ :=
  ⟨fun ⟨θ, h⟩ => ⟨θ, orth_ext h.symm⟩, by rintro ⟨θ, rfl⟩; exact ⟨θ, rfl⟩⟩

lemma not_mem_so2 {g : orth} : g ∉ so2 ↔ ∃ φ, g = ref φ := by
  constructor
  · intro h
    exact (orth_cases g).resolve_left fun r => h (mem_so2.2 r)
  · rintro ⟨φ, rfl⟩ h
    obtain ⟨θ, h⟩ := mem_so2.1 h
    exact rot_ne θ φ h.symm

/-- The coset of `Ref(0)` is the set of reflections. -/
lemma coset (g : orth) : (∃ r ∈ so2, g = r * ref 0) ↔ ∃ φ, g = ref φ := by
  have e (φ : ℝ) : ref φ = rot (2 * φ) * ref 0 :=
    orth_ext (by change act _ = act _ ∘ act _; rw [← act_mul, ← ref_eq])
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨θ, rfl⟩ := mem_so2.1 hr
    exact ⟨θ / 2, by rw [e (θ / 2), show 2 * (θ / 2) = θ by ring]⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨_, mem_so2.2 ⟨_, rfl⟩, e φ⟩

lemma index_two : so2.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨ref 0, fun g => ?_⟩
  rcases orth_cases g with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
  · refine .inr ⟨mem_so2.2 ⟨θ, rfl⟩, fun h => ?_⟩
    exact (not_mem_so2 (g := rot θ * ref 0)).2
      ((coset (rot θ * ref 0)).1 ⟨rot θ, mem_so2.2 ⟨θ, rfl⟩, rfl⟩) h
  · refine .inl ⟨?_, not_mem_so2.2 ⟨φ, rfl⟩⟩
    rw [ref_mul]; exact mem_so2.2 ⟨_, rfl⟩

/-- The matrix of an element of `O₂`. -/
noncomputable def mat (g : orth) : Matrix (Fin 2) (Fin 2) ℝ := (matrix_of g.2).choose

lemma act_mat (g : orth) : ⇑g.1 = act (mat g) := (matrix_of g.2).choose_spec.1

lemma mat_mul (g h : orth) : mat (g * h) = mat g * mat h := by
  apply act_injective
  rw [act_mul, ← act_mat, ← act_mat, ← act_mat]; rfl

lemma mat_rot (θ : ℝ) : mat (rot θ) = Rot θ := act_injective (act_mat (rot θ)).symm
lemma mat_ref (φ : ℝ) : mat (ref φ) = Ref φ := act_injective (act_mat (ref φ)).symm

noncomputable def sgn (g : orth) : ℤˣ := if (mat g).det = 1 then 1 else -1

lemma sgn_cast (g : orth) : (((sgn g : ℤˣ) : ℤ) : ℝ) = (mat g).det := by
  rcases orth_cases g with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
  · simp [sgn, mat_rot, det_rot]
  · rw [sgn, mat_ref, det_ref, if_neg (by norm_num)]; simp

/-- The determinant as a homomorphism to `{1, -1}`. -/
noncomputable def detHom : orth →* ℤˣ := MonoidHom.mk' sgn fun g h => by
  apply Units.ext
  apply Int.cast_injective (α := ℝ)
  rw [Units.val_mul, Int.cast_mul, sgn_cast, sgn_cast, sgn_cast, mat_mul, det_mul]

/-- grp.linear.rotation-reflection-rules.proof-multiply-the-matrices -/
theorem matrixRules :
    -- (R1), (R2), (R3), for the matrices and for the maps
    ((∀ a b, Rot a * Rot b = Rot (a + b)) ∧ (∀ p q, Ref p * Ref q = Rot (2 * (p - q))) ∧
      (∀ p t, Ref p * Rot t * Ref p = Rot (-t)) ∧ CompositionRules) ∧
    -- `O₂` is a group: every element is a permutation, and `O₂` is a subgroup of the permutations
    (∀ f, f ∈ O2 ↔ ∃ g ∈ orth, ⇑g = f) ∧
    -- `SO₂` is an abelian subgroup of index `2`, and the other coset is the set of reflections
    ((∀ g : orth, g ∈ so2 ↔ ⇑g.1 ∈ SO2) ∧ (∀ g ∈ so2, ∀ h ∈ so2, g * h = h * g) ∧ so2.index = 2 ∧
      (∀ g : orth, g ∉ so2 ↔ ∃ φ, ⇑g.1 = act (Ref φ)) ∧
      ∀ g : orth, (∃ r ∈ so2, g = r * ref 0) ↔ ∃ φ, ⇑g.1 = act (Ref φ)) ∧
    -- the determinant
    (∃ δ : orth →* ℤˣ, (∀ (g : orth) A, ⇑g.1 = act A → (((δ g : ℤˣ) : ℤ) : ℝ) = A.det) ∧
      Function.Surjective δ ∧ δ.ker = so2) ∧
    -- `O₂` is not abelian
    ¬ ∀ g h : orth, g * h = h * g := by
  have ref_iff (g : orth) : (∃ φ, g = ref φ) ↔ ∃ φ, ⇑g.1 = act (Ref φ) :=
    exists_congr fun φ => ⟨fun h => by rw [h, coe_ref], fun h => orth_ext h⟩
  refine ⟨⟨r1, r2, r3, rules⟩, fun f => ⟨fun h => ⟨_, (toOrth f h).2, rfl⟩, ?_⟩,
    ⟨fun _ => Iff.rfl, ?_, index_two, fun g => not_mem_so2.trans (ref_iff g),
      fun g => (coset g).trans (ref_iff g)⟩, ⟨detHom, ?_, ?_, ?_⟩, fun comm => ?_⟩
  · rintro ⟨g, hg, rfl⟩; exact hg
  · intro g hg h hh
    obtain ⟨a, rfl⟩ := mem_so2.1 hg
    obtain ⟨b, rfl⟩ := mem_so2.1 hh
    rw [rot_mul, rot_mul, add_comm]
  · intro g A h
    rw [act_mat] at h
    rw [← act_injective h]; exact sgn_cast g
  · intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨ref 0, ?_⟩
      change sgn _ = _
      rw [sgn, mat_ref, det_ref, if_neg (by norm_num)]
  · ext g
    rw [MonoidHom.mem_ker]
    change sgn g = 1 ↔ _
    rcases orth_cases g with ⟨θ, rfl⟩ | ⟨φ, rfl⟩
    · simp only [sgn, mat_rot, det_rot, if_true, true_iff]; exact mem_so2.2 ⟨θ, rfl⟩
    · rw [sgn, mat_ref, det_ref, if_neg (by norm_num)]
      exact iff_of_false (by decide) (not_mem_so2.2 ⟨φ, rfl⟩)
  · -- `Ref(0) Rot(π/2) Ref(0) = Rot(-π/2) ≠ Rot(π/2)`
    have h := ref_rot_ref 0 (Real.pi / 2)
    rw [comm (ref 0), mul_assoc, ref_sq, mul_one] at h
    have := act_injective (congrArg (fun g : orth => ⇑g.1) h)
    obtain ⟨k, hk⟩ := (rot_eq_iff _ _).1 this
    have h2 : (1 : ℝ) = k * 2 := by
      have := Real.pi_pos
      have e : Real.pi * 1 = Real.pi * (k * 2) := by linarith
      exact mul_left_cancel₀ this.ne' e
    have h3 : (1 : ℤ) = k * 2 := by exact_mod_cast h2
    omega

end Arche.Lessons.CertFour.LinEuclidean.RulesMatrices
