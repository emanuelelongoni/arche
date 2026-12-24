import Arche.Lessons.LieStructure.Base

/-! Weights and vectors of highest weight: steps 1 and 2 of
`ring.lie-structure.highest-weight.proof`. -/
namespace Arche.Lessons.LieStructure.Weights
open Module LieAlgebra LieAlgebras.Semisimple LieAlgebras.Sl2 Shared Toral RootSpaces Base Ladders
attribute [local instance 100] LieRing.ofAssociativeRing
universe u
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

variable (H V) in
/-- The vectors with the weight `μ`, together with 0. -/
def wt (μ : Dual ℂ H) : Submodule ℂ V where
  carrier := {v | ∀ h : H, ⁅(h : L), v⁆ = μ h • v}
  add_mem' hx hy h := by rw [lie_add, hx h, hy h, smul_add]
  zero_mem' h := by simp
  smul_mem' c x hx h := by rw [lie_smul, hx h, smul_comm]

lemma lie_wt {α μ : Dual ℂ H} {x : L} {v : V} (hx : x ∈ rootSpace H α) (hv : v ∈ wt H V μ) :
    ⁅x, v⁆ ∈ wt H V (α + μ) := fun h => by
  rw [leibniz_lie, hx h, hv h, smul_lie, lie_smul, LinearMap.add_apply, add_smul]

/-- A vector of highest weight for the positive roots `P`. -/
def IsHighest (P : Set (Dual ℂ H)) (v : V) (μ : Dual ℂ H) : Prop :=
  v ≠ 0 ∧ v ∈ wt H V μ ∧ ∀ α ∈ P, ∀ x ∈ rootSpace H α, ⁅x, v⁆ = 0

section Independent
variable [FiniteDimensional ℂ L]

variable (V) in
/-- Weight spaces for different weights are independent. -/
lemma indep (hH : IsToral H) : iSupIndep (wt H V) := by
  let f : H → End ℂ V := fun h => LieModule.toEnd ℂ L V (h : L)
  have cm (h k : H) : Commute (f h) (f k) := by
    rw [commute_iff_lie_eq, ← LieHom.map_lie, commutative hH h k h.2 k.2, map_zero]
  have ind := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    fun i j φ => End.mapsTo_maxGenEigenspace_of_comm (cm j i) φ
  have ind' := ind.comp (f := fun α : Dual ℂ H => (α : H → ℂ)) DFunLike.coe_injective
  refine ind'.mono fun α x hx => ?_
  simp only [Function.comp, Submodule.mem_iInf]
  intro h
  rw [End.mem_maxGenEigenspace]
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply]
  change ⁅(h : L), x⁆ - α h • x = 0
  rw [hx h, sub_self]

lemma pickW (hH : IsToral H) {κ : Type*} {W : κ → Submodule ℂ V} {g : κ → Dual ℂ H}
    (hg : Function.Injective g) (hW : ∀ k, W k ≤ wt H V (g k)) {x : V} (hx : x ∈ ⨆ k, W k)
    (nx : x ≠ 0) {μ : Dual ℂ H} (hμ : x ∈ wt H V μ) : ∃ k, μ = g k ∧ x ∈ W k := by
  have dis := (indep V hH) μ
  rw [Submodule.disjoint_def] at dis
  by_cases ex : ∃ k, μ = g k
  · obtain ⟨k, rfl⟩ := ex
    refine ⟨k, rfl, ?_⟩
    have le : ⨆ k, W k ≤ W k ⊔ ⨆ ν, ⨆ (_ : ν ≠ g k), wt H V ν := by
      refine iSup_le fun j => ?_
      by_cases e : j = k
      · rw [e]; exact le_sup_left
      · exact le_sup_of_le_right ((hW j).trans (le_iSup₂_of_le (g j) (hg.ne e) le_rfl))
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp (le hx)
    have : z = 0 := dis z (by
      have := Submodule.sub_mem _ hμ (hW k hy)
      rwa [add_sub_cancel_left] at this) hz
    rw [this, add_zero]; exact hy
  · exfalso
    refine nx (dis x hμ ?_)
    refine (iSup_le fun j => ?_ : ⨆ k, W k ≤ _) hx
    exact (hW j).trans (le_iSup₂_of_le (g j) (fun e => ex ⟨j, e.symm⟩) le_rfl)
end Independent

variable [FiniteDimensional ℂ L] {ι : Type} [Fintype ι]
variable (hL : NoSolvable L) (hH : IsMaxToral H) {a : ι → Dual ℂ H} {P : Set (Dual ℂ H)}
  (hb : IsBase a P) {e f : ι → L} (g : IsGen a (fun i => cow hL hH (a i)) e f)

/-! ### Relations of the generators on `V` -/
section Rel
include g
omit [Fintype ι] in
lemma relHF (i : ι) (x : V) (h : H) : ⁅(h : L), ⁅f i, x⁆⁆ = ⁅f i, ⁅(h : L), x⁆⁆ + (-(a i h)) • ⁅f i, x⁆ := by
  rw [leibniz_lie, g.hf i h, smul_lie, add_comm]; rfl
omit [Fintype ι] in
lemma relHE (i : ι) (x : V) (h : H) : ⁅(h : L), ⁅e i, x⁆⁆ = ⁅e i, ⁅(h : L), x⁆⁆ + a i h • ⁅e i, x⁆ := by
  rw [leibniz_lie, g.he i h, smul_lie, add_comm]
omit [Fintype ι] [Module ℂ V] [LieModule ℂ L V] in
lemma relEF (i : ι) (x : V) : ⁅e i, ⁅f i, x⁆⁆ = ⁅f i, ⁅e i, x⁆⁆ + ⁅(cow hL hH (a i) : L), x⁆ := by
  rw [leibniz_lie, g.ef i, add_comm]
include hb
lemma r1 (i : ι) (x : V) : ⁅(cow hL hH (a i) : L), ⁅e i, x⁆⁆ =
    ⁅e i, ⁅(cow hL hH (a i) : L), x⁆⁆ + (2 : ℂ) • ⁅e i, x⁆ := by
  rw [relHE hL hH g, cow_simple hL hH hb]
lemma r2 (i : ι) (x : V) : ⁅(cow hL hH (a i) : L), ⁅f i, x⁆⁆ =
    ⁅f i, ⁅(cow hL hH (a i) : L), x⁆⁆ + (-2 : ℂ) • ⁅f i, x⁆ := by
  rw [relHF hL hH g, cow_simple hL hH hb]
omit [Module ℂ V] [LieModule ℂ L V] in
lemma cross_act {i j : ι} (hij : i ≠ j) (x : V) : ⁅e i, ⁅f j, x⁆⁆ = ⁅f j, ⁅e i, x⁆⁆ := by
  rw [leibniz_lie, cross hL hH hb g hij, zero_lie, zero_add]
end Rel

include hL hH hb g in
/-- A subspace that all `e_i` and `f_i` map into itself is invariant. -/
lemma stable_all (U : Submodule ℂ V) (h : ∀ i, ∀ v ∈ U, ⁅e i, v⁆ ∈ U ∧ ⁅f i, v⁆ ∈ U) (x : L) :
    ∀ v ∈ U, ⁅x, v⁆ ∈ U := by
  let S : LieSubalgebra ℂ L :=
    { carrier := {x | ∀ v ∈ U, ⁅x, v⁆ ∈ U}
      add_mem' := fun hx hy v hv => by rw [add_lie]; exact U.add_mem (hx v hv) (hy v hv)
      zero_mem' := fun v _ => by rw [zero_lie]; exact U.zero_mem
      smul_mem' := fun c x hx v hv => by rw [smul_lie]; exact U.smul_mem c (hx v hv)
      lie_mem' := fun {x y} hx hy v hv => by
        rw [lie_lie]; exact U.sub_mem (hx _ (hy v hv)) (hy _ (hx v hv)) }
  have : S = ⊤ := generate hL hH hb g S fun i => ⟨fun v hv => (h i v hv).1, fun v hv => (h i v hv).2⟩
  have m : x ∈ S := by rw [this]; trivial
  exact m

include hL hH hb g in
/-- A vector killed by all `e_i` is killed by the root spaces of the positive roots. -/
lemma killed {v : V} (h : ∀ i, ⁅e i, v⁆ = 0) : ∀ α ∈ P, ∀ x ∈ rootSpace H α, ⁅x, v⁆ = 0 := by
  let S : LieSubalgebra ℂ L :=
    { carrier := {x | ⁅x, v⁆ = 0}
      add_mem' := fun {x y} hx hy => by
        change ⁅x + y, v⁆ = 0
        rw [add_lie, show ⁅x, v⁆ = 0 from hx, show ⁅y, v⁆ = 0 from hy, add_zero]
      zero_mem' := zero_lie v
      smul_mem' := fun c x hx => by
        change ⁅c • x, v⁆ = 0
        rw [smul_lie, show ⁅x, v⁆ = 0 from hx, smul_zero]
      lie_mem' := fun {x y} hx hy => by
        change ⁅⁅x, y⁆, v⁆ = 0
        rw [lie_lie, show ⁅x, v⁆ = 0 from hx, show ⁅y, v⁆ = 0 from hy, lie_zero, lie_zero, sub_zero] }
  exact fun α hα x hx => (generated hL hH hb g S hα).1 h hx

/-! ### Step 2 -/
/-- The vector `f_(i₁) ⋯ f_(i_k) v`. -/
def word (f : ι → L) (v : V) : List ι → V
  | [] => v
  | i :: l => ⁅f i, word f v l⁆

/-- The span of the vectors `f_(i₁) ⋯ f_(i_n) v` in which the index `i` occurs `k i` times. -/
def layer [DecidableEq ι] (f : ι → L) (v : V) (k : ι → ℕ) : Submodule ℂ V :=
  Submodule.span ℂ (word f v '' {l | ∀ i, l.count i = k i})

section Step2
variable [DecidableEq ι]

omit [LieAlgebra ℂ L] [LieModule ℂ L V] [FiniteDimensional ℂ L] [Fintype ι] in
lemma word_layer (v : V) (l : List ι) : word f v l ∈ layer f v fun i => l.count i :=
  Submodule.subset_span ⟨l, fun _ => rfl, rfl⟩

include g in
lemma word_weight {v : V} {μ : Dual ℂ H} (hv : v ∈ wt H V μ) (l : List ι) :
    word f v l ∈ wt H V (μ - ∑ i, l.count i • a i) := by
  induction l with
  | nil => simpa [word] using hv
  | cons j l ih =>
    have := lie_wt (g.hf j) ih
    have q : -a j + (μ - ∑ i, l.count i • a i) = μ - ∑ i, (j :: l).count i • a i := by
      have : ∑ i, (j :: l).count i • a i = ∑ i, l.count i • a i + a j := by
        simp only [List.count_cons, add_smul, Finset.sum_add_distrib]
        simp [ite_smul]
      rw [this]; abel
    rwa [q] at this

include g in
lemma layer_weight {v : V} {μ : Dual ℂ H} (hv : v ∈ wt H V μ) (k : ι → ℕ) :
    layer f v k ≤ wt H V (μ - ∑ i, k i • a i) := by
  rw [layer, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  have := word_weight hL hH g hv l
  simp only [Set.mem_setOf_eq] at hl
  simp only [hl] at this
  exact this

include hL hH hb g in
/-- Step 2: the span of the words is invariant. -/
theorem span_invariant {v : V} {μ : Dual ℂ H} (hv : IsHighest P v μ) (x : L) :
    ∀ w ∈ ⨆ k, layer f v k, ⁅x, w⁆ ∈ ⨆ k, layer f v k := by
  have mem (l : List ι) : word f v l ∈ ⨆ k, layer f v k :=
    Submodule.mem_iSup_of_mem _ (word_layer v l)
  -- a map that sends the words into the span
  have st (y : L) (h : ∀ l, ⁅y, word f v l⁆ ∈ ⨆ k, layer f v k) :
      ∀ w ∈ ⨆ k, layer f v k, ⁅y, w⁆ ∈ ⨆ k, layer f v k := by
    have le : ⨆ k, layer f v k ≤ (⨆ k, layer f v k).comap (LieModule.toEnd ℂ L V y) := by
      refine iSup_le fun k => ?_
      rw [layer, Submodule.span_le]
      rintro _ ⟨l, -, rfl⟩
      exact h l
    exact fun w hw => le hw
  refine stable_all hL hH hb g _ (fun j w hw => ⟨st (e j) (fun l => ?_) w hw,
    st (f j) (fun l => mem (j :: l)) w hw⟩) x
  induction l with
  | nil =>
    change ⁅e j, v⁆ ∈ _
    rw [hv.2.2 (a j) (hb.mem j) (e j) (g.he j)]; exact Submodule.zero_mem _
  | cons i l ih =>
    have fs := st (f i) (fun l => mem (i :: l)) _ ih
    change ⁅e j, ⁅f i, word f v l⁆⁆ ∈ _
    by_cases ij : j = i
    · subst ij
      rw [relEF hL hH g, word_weight hL hH g hv.2.1 l]
      exact Submodule.add_mem _ fs (Submodule.smul_mem _ _ (mem l))
    · rw [cross_act hL hH hb g ij]; exact fs

/-- Step 2: the subrepresentation generated by a vector of highest weight. -/
def gen {v : V} {μ : Dual ℂ H} (hv : IsHighest P v μ) : LieSubmodule ℂ L V :=
  { ⨆ k, layer f v k with lie_mem := fun {x w} hw => span_invariant hL hH hb g hv x w hw }

lemma mem_gen {v : V} {μ : Dual ℂ H} (hv : IsHighest P v μ) : v ∈ gen hL hH hb g hv := by
  change v ∈ ⨆ k, layer f v k
  exact Submodule.mem_iSup_of_mem _ (word_layer (f := f) v [])

omit [LieAlgebra ℂ L] [LieModule ℂ L V] [FiniteDimensional ℂ L] [Fintype ι] in
lemma layer_zero (v : V) : layer f v 0 = Submodule.span ℂ {v} := by
  rw [layer]
  congr 1
  ext x
  constructor
  · rintro ⟨l, hl, rfl⟩
    have : l = [] := by
      cases l with
      | nil => rfl
      | cons j l => have := hl j; simp at this
    rw [this]; rfl
  · rintro rfl; exact ⟨[], by simp, rfl⟩

include g in
/-- Step 2: the weights in the generated subrepresentation. -/
theorem weights {v : V} {μ ν : Dual ℂ H} (hv : v ∈ wt H V μ) {x : V} (hx : x ∈ ⨆ k, layer f v k)
    (nx : x ≠ 0) (wx : x ∈ wt H V ν) (hb : IsBase a P) :
    ∃ k : ι → ℕ, ν = μ - ∑ i, k i • a i ∧ x ∈ layer f v k :=
  pickW hH.1 (g := fun k : ι → ℕ => μ - ∑ i, k i • a i)
    (fun _ _ h => hb.injective (sub_right_injective h)) (layer_weight hL hH g hv) hx nx wx

omit [LieAlgebra ℂ L] [LieModule ℂ L V] [FiniteDimensional ℂ L] in
/-- The spaces of Step 2 have finite dimension. -/
lemma layer_finite (v : V) (k : ι → ℕ) : FiniteDimensional ℂ (layer f v k) := by
  apply FiniteDimensional.span_of_finite
  apply Set.Finite.image
  refine (List.finite_length_eq ι (∑ i, k i)).subset fun l hl => ?_
  have h (i : ι) : l.count i = k i := hl i
  simp only [Set.mem_setOf_eq, ← h]
  rw [← List.sum_toFinset_count_eq_length l]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
    List.count_eq_zero.mpr fun h => hi (List.mem_toFinset.mpr h)
end Step2

end Arche.Lessons.LieStructure.Weights
