import Arche.Lessons.First.W6Modules.Numbers
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# The group `ℤ²` as a module over four rings

Certificate for `mod.first.eg-plane`.  The group `A = ℤ²` is `Fin 2 → ℤ`; the column with
entries `x, y` is `![x, y]`.  The four module structures are named terms, and `act m r v` is the
product `rv` for the structure `m`.
-/

namespace Arche.Lessons.First.W6Modules.Plane

open Action Numbers Matrix

/-- The additive group of columns of two integers. -/
abbrev Col := Fin 2 → ℤ

/-- Two by two integer matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

theorem col_eta (v : Col) : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl

theorem col_ext {x y x' y' : ℤ} (hx : x = x') (hy : y = y') : (![x, y] : Col) = ![x', y'] := by
  rw [hx, hy]

/-! ### Independence, generation and bases for a named structure -/

section Named

variable {R A : Type*} [Ring R] [AddCommGroup A]

/-- Linear independence for the structure `m`. -/
def Indep {ι : Type*} (m : Module R A) (v : ι → A) : Prop :=
  letI := m
  LinearIndependent R v

/-- The family generates the module `m`. -/
def Gen {ι : Type*} (m : Module R A) (v : ι → A) : Prop :=
  letI := m
  Submodule.span R (Set.range v) = ⊤

/-- A basis: linearly independent and generating. -/
def IsBasis {ι : Type*} (m : Module R A) (v : ι → A) : Prop := Indep m v ∧ Gen m v

/-- A single element is a basis if every element is `rv` for exactly one `r`. -/
theorem single_isBasis (m : Module R A) (v : A) (h0 : ∀ r, act m r v = 0 → r = 0)
    (h1 : ∀ a, ∃ r, act m r v = a) : IsBasis m fun _ : Unit => v := by
  let _ := m
  refine ⟨?_, ?_⟩
  · refine linearIndependent_iff.2 fun l hl => ?_
    rw [Finsupp.linearCombination_unique] at hl
    ext
    exact h0 _ hl
  · refine Submodule.eq_top_iff'.2 fun a => ?_
    obtain ⟨r, rfl⟩ := h1 a
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨(), rfl⟩)

/-- A family with a member that is killed by some `r ≠ 0` is not linearly independent. -/
theorem not_indep {ι : Type*} (m : Module R A) (v : ι → A) (i : ι) {r : R} (hr : r ≠ 0)
    (h : act m r (v i) = 0) : ¬ Indep m v := by
  let _ := m
  intro hv
  have := linearIndependent_iff.1 hv (Finsupp.single i r)
    (by rw [Finsupp.linearCombination_single]; exact h)
  exact hr (Finsupp.single_eq_zero.1 this)

/-- Letting more elements act can only make submodules disappear. -/
theorem isSub_of_hom {S : Type*} [Ring S] (m : Module R A) (n : Module S A) (j : S →+* R)
    (hj : ∀ s a, act n s a = act m (j s) a) (T : Set A) (hT : IsSub m T) : IsSub n T := by
  obtain ⟨H, rfl⟩ : ∃ H : AddSubgroup A, (H : Set A) = T := by
    let _ := m
    obtain ⟨N, hN⟩ := hT
    exact ⟨N.toAddSubgroup, hN⟩
  rw [isSub_iff] at hT ⊢
  intro s a ha
  rw [hj]
  exact hT _ a ha

end Named

/-! ### Subgroups used in the example -/

/-- All columns `(x, 0)`. -/
def axis : AddSubgroup Col where
  carrier := {v | v 1 = 0}
  zero_mem' := rfl
  add_mem' {v w} hv hw := by
    change v 1 + w 1 = 0
    rw [show v 1 = 0 from hv, show w 1 = 0 from hw, add_zero]
  neg_mem' {v} hv := by
    change -v 1 = 0
    rw [show v 1 = 0 from hv, neg_zero]

/-- All columns `(x, x)`. -/
def diagonal : AddSubgroup Col where
  carrier := {v | v 0 = v 1}
  zero_mem' := rfl
  add_mem' hv hw := congrArg₂ (· + ·) hv hw
  neg_mem' hv := congrArg Neg.neg hv

/-- All columns with `x + y` even. -/
def evenSum : AddSubgroup Col where
  carrier := {v | Even (v 0 + v 1)}
  zero_mem' := ⟨0, rfl⟩
  add_mem' {v w} hv hw := by
    have := Even.add (show Even (v 0 + v 1) from hv) (show Even (w 0 + w 1) from hw)
    change Even (v 0 + w 0 + (v 1 + w 1))
    rwa [add_add_add_comm]
  neg_mem' {v} hv := by
    have := Even.neg (show Even (v 0 + v 1) from hv)
    change Even (-v 0 + -v 1)
    rwa [← neg_add]

theorem mem_axis {v : Col} : v ∈ axis ↔ v 1 = 0 := Iff.rfl
theorem mem_diagonal {v : Col} : v ∈ diagonal ↔ v 0 = v 1 := Iff.rfl
theorem mem_evenSum {v : Col} : v ∈ evenSum ↔ Even (v 0 + v 1) := Iff.rfl

/-! ### The integers -/

theorem int_basis : IsBasis (usual Col) ![(![1, 0] : Col), ![0, 1]] := by
  let _ := usual Col
  refine ⟨?_, ?_⟩
  · refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h0 : s * 1 + t * 0 = 0 := congrFun h 0
    have h1 : s * 0 + t * 1 = 0 := congrFun h 1
    constructor <;> linarith
  · refine Submodule.eq_top_iff'.2 fun v => ?_
    have e : v = v 0 • (![1, 0] : Col) + v 1 • (![0, 1] : Col) := by
      ext i; fin_cases i <;> simp
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-! ### The Gaussian integers -/

/-- `(a+bi)(x,y) = (ax-by, bx+ay)`. -/
@[reducible] def gauss : Module GaussianInt Col :=
  ofLaws (fun z v => ![z.re * v 0 - z.im * v 1, z.im * v 0 + z.re * v 1])
    (fun z v w => by ext i; fin_cases i <;> simp <;> ring)
    (fun z w v => by ext i; fin_cases i <;> simp <;> ring)
    (fun z w v => by ext i; fin_cases i <;> simp <;> ring)
    (fun v => by ext i; fin_cases i <;> simp)

theorem act_gaussCol (z : GaussianInt) (v : Col) :
    act gauss z v = ![z.re * v 0 - z.im * v 1, z.im * v 0 + z.re * v 1] := rfl

/-- The action is the multiplication of complex numbers, if `(x,y)` is read as `x+yi`. -/
theorem gauss_complex (a b x y : ℤ) :
    ((act gauss ⟨a, b⟩ ![x, y] 0 : ℤ) : ℂ) + ((act gauss ⟨a, b⟩ ![x, y] 1 : ℤ) : ℂ) * Complex.I =
      (a + b * Complex.I) * (x + y * Complex.I) := by
  change ((a * x - b * y : ℤ) : ℂ) + ((b * x + a * y : ℤ) : ℂ) * Complex.I = _
  push_cast
  linear_combination (-(b * y) : ℂ) * Complex.I_mul_I

theorem gauss_basis : IsBasis gauss fun _ : Unit => (![1, 0] : Col) := by
  have e : ∀ z : GaussianInt, act gauss z ![1, 0] = ![z.re, z.im] := fun z =>
    col_ext (by simp) (by simp)
  refine single_isBasis _ _ (fun z h => ?_) fun v => ⟨⟨v 0, v 1⟩, ?_⟩
  · rw [e] at h
    exact Zsqrtd.ext (congrFun h 0) (congrFun h 1)
  · rw [e, col_eta]

/-- The submodules are the subgroups that the quarter turn maps into themselves. -/
theorem gauss_sub (H : AddSubgroup Col) :
    IsSub gauss (H : Set Col) ↔ ∀ v ∈ H, (![-v 1, v 0] : Col) ∈ H := by
  rw [isSub_iff]
  constructor
  · intro h v hv
    have := h ⟨0, 1⟩ v hv
    rwa [act_gaussCol, show (![(0 : ℤ) * v 0 - 1 * v 1, 1 * v 0 + 0 * v 1] : Col) = ![-v 1, v 0]
      from col_ext (by ring) (by ring)] at this
  · intro h z v hv
    have e : act gauss z v = z.re • v + z.im • (![-v 1, v 0] : Col) := by
      rw [act_gaussCol]
      ext i; fin_cases i <;> simp <;> ring
    rw [e]
    exact H.add_mem (H.zsmul_mem hv _) (H.zsmul_mem (h v hv) _)

theorem gauss_axis : ¬ IsSub gauss (axis : Set Col) := fun h =>
  one_ne_zero (α := ℤ) (mem_axis.1 ((gauss_sub axis).1 h ![1, 0] rfl))

/-! ### Pairs of integers -/

/-- `(a,b)(x,y) = (ax, by)`. -/
@[reducible] def pairs : Module (ℤ × ℤ) Col :=
  ofLaws (fun r v => ![r.1 * v 0, r.2 * v 1])
    (fun r v w => by ext i; fin_cases i <;> simp <;> ring)
    (fun r s v => by ext i; fin_cases i <;> simp <;> ring)
    (fun r s v => by ext i; fin_cases i <;> simp <;> ring)
    (fun v => by ext i; fin_cases i <;> simp)

theorem act_pairs (r : ℤ × ℤ) (v : Col) : act pairs r v = ![r.1 * v 0, r.2 * v 1] := rfl

theorem pairs_basis : IsBasis pairs fun _ : Unit => (![1, 1] : Col) := by
  have e : ∀ r : ℤ × ℤ, act pairs r ![1, 1] = ![r.1, r.2] := fun r =>
    col_ext (by simp) (by simp)
  refine single_isBasis _ _ (fun r h => ?_) fun v => ⟨(v 0, v 1), ?_⟩
  · rw [e] at h
    exact Prod.ext (congrFun h 0) (congrFun h 1)
  · rw [e, col_eta]

theorem pairs_kill : act pairs (0, 1) ![1, 0] = 0 := by
  rw [act_pairs]; ext i; fin_cases i <;> simp

theorem pairs_not_indep : ¬ Indep pairs fun _ : Unit => (![1, 0] : Col) :=
  not_indep pairs _ () (r := (0, 1)) (by decide) pairs_kill

theorem pairs_axis : IsSub pairs (axis : Set Col) :=
  (isSub_iff pairs axis).2 fun r v hv => by
    change r.2 * v 1 = 0
    rw [mem_axis.1 hv, mul_zero]

theorem pairs_diagonal : ¬ IsSub pairs (diagonal : Set Col) := fun h => by
  have h1 := (isSub_iff pairs diagonal).1 h (1, 0) ![1, 1] rfl
  have h2 : (1 : ℤ) * 1 = 0 * 1 := mem_diagonal.1 h1
  norm_num at h2

/-! ### Two by two matrices -/

theorem act_mat (a b c d : ℤ) (v : Col) :
    act (columns ℤ) !![a, b; c, d] v = ![a * v 0 + b * v 1, c * v 0 + d * v 1] := by
  rw [act_columns]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The matrix with columns `(x,y)` and `0` sends `(1,0)` to `(x,y)`. -/
theorem mat_reach (x y : ℤ) : act (columns ℤ) !![x, 0; y, 0] ![1, 0] = ![x, y] := by
  rw [act_mat]; exact col_ext (by simp) (by simp)

theorem mat_gen : Gen (columns ℤ) fun _ : Unit => (![1, 0] : Col) := by
  let _ := columns ℤ
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have h := mat_reach (v 0) (v 1)
  rw [col_eta] at h
  rw [← h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)

/-- A non-zero column is killed by a non-zero matrix. -/
theorem mat_kill (v : Col) (hv : v ≠ 0) :
    (!![-v 1, v 0; 0, 0] : Mat) ≠ 0 ∧ act (columns ℤ) !![-v 1, v 0; 0, 0] v = 0 := by
  refine ⟨fun h => hv ?_, ?_⟩
  · have h0 : -v 1 = 0 := congrFun (congrFun h 0) 0
    have h1 : v 0 = 0 := congrFun (congrFun h 0) 1
    rw [← col_eta v, h1, neg_eq_zero.1 h0]
    ext i; fin_cases i <;> rfl
  · rw [act_mat]
    ext i; fin_cases i <;> simp [mul_comm]

/-- No family with a member is linearly independent. -/
theorem mat_not_indep {ι : Type*} (v : ι → Col) (i : ι) : ¬ Indep (columns ℤ) v := by
  by_cases h : v i = 0
  · exact not_indep _ v i (r := 1) one_ne_zero (by rw [h, act_columns, Matrix.mulVec_zero])
  · exact not_indep _ v i (mat_kill _ h).1 (mat_kill _ h).2

/-- The empty family does not generate `A`. -/
theorem mat_empty {ι : Type*} [IsEmpty ι] (v : ι → Col) : ¬ Gen (columns ℤ) v := by
  let _ := columns ℤ
  intro h
  have h1 : (![1, 0] : Col) ∈ Submodule.span Mat (Set.range v) := by
    rw [show Submodule.span Mat (Set.range v) = ⊤ from h]; trivial
  rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h1
  exact one_ne_zero (α := ℤ) (congrFun h1 0)

theorem mat_no_basis {ι : Type*} (v : ι → Col) : ¬ IsBasis (columns ℤ) v := by
  rintro ⟨h1, h2⟩
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i⟩⟩
  · exact mat_empty v h2
  · exact mat_not_indep v i h1

/-- The group `gA`. -/
def multiples (g : ℕ) : AddSubgroup Col := (zsmulAddGroupHom (α := Col) (g : ℤ)).range

theorem mem_multiples {g : ℕ} {v : Col} : v ∈ multiples g ↔ ∃ w : Col, (g : ℤ) • w = v := Iff.rfl

/-- The matrices with a single entry `1` give four more members. -/
theorem mat_units (H : AddSubgroup Col) (h : ∀ r, ∀ v ∈ H, act (columns ℤ) r v ∈ H) (x y : ℤ)
    (hv : (![x, y] : Col) ∈ H) :
    (![x, 0] : Col) ∈ H ∧ (![0, x] : Col) ∈ H ∧ (![y, 0] : Col) ∈ H ∧ (![0, y] : Col) ∈ H := by
  have h1 := h !![1, 0; 0, 0] _ hv
  have h2 := h !![0, 0; 1, 0] _ hv
  have h3 := h !![0, 1; 0, 0] _ hv
  have h4 := h !![0, 0; 0, 1] _ hv
  rw [act_mat] at h1 h2 h3 h4
  simp only [cons_val_zero, cons_val_one, one_mul, zero_mul, add_zero, zero_add]
    at h1 h2 h3 h4
  exact ⟨h1, h2, h3, h4⟩

/-- The submodules are the groups `gA` with `g ≥ 0`. -/
theorem mat_sub (T : Set Col) :
    IsSub (columns ℤ) T ↔ ∃ g : ℕ, T = {v | ∃ w : Col, (g : ℤ) • w = v} := by
  constructor
  · intro hT
    obtain ⟨H, rfl⟩ : ∃ H : AddSubgroup Col, (H : Set Col) = T := by
      let _ := columns ℤ
      obtain ⟨N, hN⟩ := hT
      exact ⟨N.toAddSubgroup, hN⟩
    have h := (isSub_iff _ H).1 hT
    -- the subgroup `{x : (x,0) ∈ N}` of `ℤ`
    let I : AddSubgroup ℤ :=
      { carrier := {x | (![x, 0] : Col) ∈ H}
        zero_mem' := by
          change (![0, 0] : Col) ∈ H
          rw [show (![0, 0] : Col) = 0 by ext i; fin_cases i <;> rfl]
          exact H.zero_mem
        add_mem' := fun {x y} hx hy => by
          have := H.add_mem hx hy
          rwa [show (![x, 0] : Col) + ![y, 0] = ![x + y, 0] by
            ext i; fin_cases i <;> simp] at this
        neg_mem' := fun {x} hx => by
          have := H.neg_mem hx
          rwa [show -(![x, 0] : Col) = ![-x, 0] by ext i; fin_cases i <;> simp] at this }
    have hI : ∀ v : Col, v ∈ H ↔ v 0 ∈ I ∧ v 1 ∈ I := by
      intro v
      constructor
      · intro hv
        rw [← col_eta v] at hv
        have := mat_units H h _ _ hv
        exact ⟨this.1, this.2.2.1⟩
      · rintro ⟨h0, h1⟩
        have h2 := (mat_units H h _ _ (show (![v 1, 0] : Col) ∈ H from h1)).2.1
        have := H.add_mem (show (![v 0, 0] : Col) ∈ H from h0) h2
        rwa [show (![v 0, 0] : Col) + ![0, v 1] = v by ext i; fin_cases i <;> simp] at this
    -- and this subgroup is `gℤ`
    obtain ⟨⟨c, hcI⟩, hc⟩ := (AddSubgroup.isAddCyclic I).exists_zsmul_surjective
    have hmem : ∀ x, x ∈ I ↔ ∃ k : ℤ, (c.natAbs : ℤ) * k = x := by
      intro x
      have h1 : x ∈ I ↔ c ∣ x := by
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := hc ⟨x, hx⟩
          exact ⟨k, by rw [mul_comm]; exact (congrArg Subtype.val hk).symm⟩
        · rintro ⟨k, rfl⟩
          rw [mul_comm]
          exact I.zsmul_mem hcI k
      rw [h1, ← Int.natAbs_dvd]
      exact ⟨fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩⟩
    refine ⟨c.natAbs, Set.ext fun v => (hI v).trans ?_⟩
    rw [hmem, hmem]
    constructor
    · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
      refine ⟨![k, l], ?_⟩
      rw [← col_eta v, ← hk, ← hl]
      ext i; fin_cases i <;> simp
    · rintro ⟨w, rfl⟩
      exact ⟨⟨w 0, rfl⟩, ⟨w 1, rfl⟩⟩
  · rintro ⟨g, rfl⟩
    refine (isSub_iff _ (multiples g)).2 ?_
    rintro r _ ⟨w, rfl⟩
    exact ⟨r *ᵥ w, (Matrix.mulVec_smul r (g : ℤ) w).symm⟩

/-! ### The matrices contain the other actions -/

/-- The integer `n` as the scalar matrix `n·1`. -/
def scalarMat : ℤ →+* Mat := Int.castRingHom Mat

theorem scalar_act (n : ℤ) (v : Col) : act (usual Col) n v = act (columns ℤ) (scalarMat n) v := by
  exact ((act_intCast (columns ℤ) n v).trans (act_int (usual Col) n v).symm).symm

/-- `a+bi` as a matrix. -/
def gaussMat : GaussianInt →+* Mat where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
  map_mul' z w := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem gauss_act (z : GaussianInt) (v : Col) :
    act gauss z v = act (columns ℤ) (gaussMat z) v := by
  change _ = act (columns ℤ) !![z.re, -z.im; z.im, z.re] v
  rw [act_mat, act_gaussCol]
  exact col_ext (by ring) (by ring)

/-- `(a,b)` as a diagonal matrix. -/
def pairMat : ℤ × ℤ →+* Mat where
  toFun r := !![r.1, 0; 0, r.2]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' r s := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' r s := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem pair_act (r : ℤ × ℤ) (v : Col) : act pairs r v = act (columns ℤ) (pairMat r) v := by
  change _ = act (columns ℤ) !![r.1, 0; 0, r.2] v
  rw [act_mat, act_pairs]
  exact col_ext (by ring) (by ring)

theorem scalarMat_injective : Function.Injective scalarMat := fun m n h => by
  have h0 : ((m : ℤ) : Mat) 0 0 = ((n : ℤ) : Mat) 0 0 := congrFun (congrFun h 0) 0
  simpa [Matrix.intCast_apply] using h0

theorem gaussMat_injective : Function.Injective gaussMat := fun _ _ h =>
  Zsqrtd.ext (congrFun (congrFun h 0) 0) (congrFun (congrFun h 1) 0)

theorem pairMat_injective : Function.Injective pairMat := fun _ _ h =>
  Prod.ext (congrFun (congrFun h 0) 0) (congrFun (congrFun h 1) 1)

theorem mat_axis : ¬ IsSub (columns ℤ) (axis : Set Col) := fun h =>
  gauss_axis (isSub_of_hom _ gauss gaussMat gauss_act _ h)

theorem gauss_even : IsSub gauss (evenSum : Set Col) := by
  rw [gauss_sub]
  intro v hv
  change Even (-v 1 + v 0)
  have h : Even (v 0 + v 1) := hv
  rw [show -v 1 + v 0 = v 0 + v 1 - 2 * v 1 by ring]
  exact h.sub (even_two_mul _)

theorem mat_even : ¬ IsSub (columns ℤ) (evenSum : Set Col) := fun h => by
  have h1 := (isSub_iff _ evenSum).1 h !![1, 0; 0, 0] ![1, 1] ⟨1, rfl⟩
  rw [act_mat] at h1
  have h2 : Even ((1 * 1 + 0 * 1 : ℤ) + (0 * 1 + 0 * 1)) := h1
  revert h2
  decide

/-- Certifies `mod.first.eg-plane`: the four actions, their bases and submodules, and the
comparison at the end. -/
theorem plane :
    -- the integers
    (IsBasis (usual Col) ![(![1, 0] : Col), ![0, 1]] ∧
      ∀ H : AddSubgroup Col, IsSub (usual Col) (H : Set Col)) ∧
    -- the Gaussian integers
    ((∀ a b x y : ℤ, act gauss ⟨a, b⟩ ![x, y] = ![a * x - b * y, b * x + a * y]) ∧
      (∀ a b x y : ℤ, ((act gauss ⟨a, b⟩ ![x, y] 0 : ℤ) : ℂ) +
        ((act gauss ⟨a, b⟩ ![x, y] 1 : ℤ) : ℂ) * Complex.I =
          (a + b * Complex.I) * (x + y * Complex.I)) ∧
      IsBasis gauss (fun _ : Unit => (![1, 0] : Col)) ∧
      (∀ H : AddSubgroup Col,
        IsSub gauss (H : Set Col) ↔ ∀ v ∈ H, (![-v 1, v 0] : Col) ∈ H) ∧
      ¬ IsSub gauss (axis : Set Col)) ∧
    -- pairs of integers
    ((∀ a b x y : ℤ, act pairs (a, b) ![x, y] = ![a * x, b * y]) ∧
      IsBasis pairs (fun _ : Unit => (![1, 1] : Col)) ∧
      act pairs (0, 1) ![1, 0] = 0 ∧ ¬ Indep pairs (fun _ : Unit => (![1, 0] : Col)) ∧
      IsSub pairs (axis : Set Col) ∧ ¬ IsSub pairs (diagonal : Set Col)) ∧
    -- two by two matrices
    ((∀ (r : Mat) (v : Col), act (columns ℤ) r v = r *ᵥ v) ∧
      Gen (columns ℤ) (fun _ : Unit => (![1, 0] : Col)) ∧
      (∀ v : Col, v ≠ 0 → (!![-v 1, v 0; 0, 0] : Mat) ≠ 0 ∧
        act (columns ℤ) !![-v 1, v 0; 0, 0] v = 0) ∧
      (∀ (ι : Type*) (v : ι → Col), ¬ IsBasis (columns ℤ) v) ∧
      ∀ T : Set Col, IsSub (columns ℤ) T ↔ ∃ g : ℕ, T = {v | ∃ w : Col, (g : ℤ) • w = v}) ∧
    -- the matrices contain the other actions and leave strictly fewer submodules
    ((∃ j : ℤ →+* Mat, Function.Injective j ∧
        ∀ n v, act (usual Col) n v = act (columns ℤ) (j n) v) ∧
      (∃ j : GaussianInt →+* Mat, Function.Injective j ∧
        ∀ z v, act gauss z v = act (columns ℤ) (j z) v) ∧
      (∃ j : ℤ × ℤ →+* Mat, Function.Injective j ∧
        ∀ r v, act pairs r v = act (columns ℤ) (j r) v) ∧
      {T | IsSub (columns ℤ) T} ⊂ {T | IsSub (usual Col) T} ∧
      {T | IsSub (columns ℤ) T} ⊂ {T | IsSub gauss T} ∧
      {T | IsSub (columns ℤ) T} ⊂ {T | IsSub pairs T}) := by
  have hZ : ∀ H : AddSubgroup Col, IsSub (usual Col) (H : Set Col) := fun H =>
    (isSub_int _ _).2 ⟨H, rfl⟩
  have strict : ∀ {S : Type} [Ring S] (n : Module S Col) (j : S →+* Mat)
      (_ : ∀ s v, act n s v = act (columns ℤ) (j s) v) (T : Set Col), IsSub n T →
      ¬ IsSub (columns ℤ) T → {T | IsSub (columns ℤ) T} ⊂ {T | IsSub n T} :=
    fun n j hj T h1 h2 => ⟨isSub_of_hom _ n j hj, fun h => h2 (h h1)⟩
  exact ⟨⟨int_basis, hZ⟩,
    ⟨fun _ _ _ _ => rfl, gauss_complex, gauss_basis, gauss_sub, gauss_axis⟩,
    ⟨fun _ _ _ _ => rfl, pairs_basis, pairs_kill, pairs_not_indep, pairs_axis, pairs_diagonal⟩,
    ⟨act_columns, mat_gen, mat_kill, fun _ v => mat_no_basis v, mat_sub⟩,
    ⟨scalarMat, scalarMat_injective, scalar_act⟩, ⟨gaussMat, gaussMat_injective, gauss_act⟩,
    ⟨pairMat, pairMat_injective, pair_act⟩,
    strict _ scalarMat scalar_act _ (hZ axis) mat_axis,
    strict _ gaussMat gauss_act _ gauss_even mat_even,
    strict _ pairMat pair_act _ pairs_axis mat_axis⟩

end Arche.Lessons.First.W6Modules.Plane
