import Arche.Lessons.Symmetric.Shared

/-!
# The Specht modules have bases over the rational numbers

The polytabloids have integer coordinates. A basis of `S^a` over `ℚ` stays a basis over each field
of characteristic `0`, with the same matrix of the invariant form and the same matrices of the
permutations.
-/
namespace Arche.Lessons.Symmetric.Rational
open Arche.Lessons.Symmetric.Shared
open Arche.Lessons.Symmetric.Submodule Finset Module
open Arche.Lessons.TableauxAndPaths.Tableaux (Y Shape)
noncomputable section
open Classical
variable {n : ℕ}

section Form
variable (K : Type) [Field K]

/-- The bilinear form for which the tabloids are orthonormal. -/
def form : V K n →ₗ[K] V K n →ₗ[K] K :=
  Finsupp.lsum K fun r => LinearMap.toSpanSingleton K _ (Finsupp.linearCombination K
    fun s => if s = r then (1 : K) else 0)

lemma form_single (r : Row n) (c : K) (y : V K n) :
    form K (Finsupp.single r c) y = c * y r := by
  have e : Finsupp.linearCombination K (fun s => if s = r then (1 : K) else 0) y = y r := by
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul, mul_ite, mul_one,
      mul_zero, sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with h
    · rfl
    · exact (not_ne_iff.mp h).symm
  simp [form, e]

lemma form_apply (x y : V K n) : form K x y = ∑ r ∈ x.support, x r * y r := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun r _ => form_single K r _ y

lemma form_symm (x y : V K n) : form K x y = form K y x := by
  have big (x y : V K n) (s : Finset (Row n)) (h : x.support ⊆ s) :
      form K x y = ∑ r ∈ s, x r * y r := by
    rw [form_apply]
    refine sum_subset h fun r _ hr => ?_
    rw [Finsupp.notMem_support_iff.mp hr, zero_mul]
  rw [big x y (x.support ∪ y.support) subset_union_left,
    big y x (x.support ∪ y.support) subset_union_right]
  exact sum_congr rfl fun r _ => mul_comm _ _

/-- The form does not change under permutations. -/
lemma form_act (p : G n) (x y : V K n) : form K (act K p x) (act K p y) = form K x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single r c =>
    rw [act_single, form_single, form_single, atRow, ← mulRow, inv_mul_cancel, relabel_one]

/-- The form of `Submodule.lean` is the same one. -/
lemma form_eq (x y : V K n) : Finsupp.linearCombination K (fun r => x r) y = form K x y := by
  rw [form_symm, form_apply, Finsupp.linearCombination_apply, Finsupp.sum]
  rfl

lemma form_pos (x : V ℚ n) (h : form ℚ x x = 0) : x = 0 := by
  rw [form_apply] at h
  ext r
  by_contra ne
  have := (sum_eq_zero_iff_of_nonneg fun r _ => mul_self_nonneg (x r)).mp h r
    (Finsupp.mem_support_iff.mpr ne)
  exact ne (mul_self_eq_zero.mp this)
end Form

variable (K : Type) [Field K] [CharZero K]

/-- Reading rational coordinates in `K`. -/
def up : V ℚ n →+ V K n := Finsupp.mapRange.addMonoidHom (algebraMap ℚ K).toAddMonoidHom

lemma up_apply (x : V ℚ n) (r : Row n) : up K x r = algebraMap ℚ K (x r) := by
  simp [up]

lemma up_smul (c : ℚ) (x : V ℚ n) : up K (c • x) = algebraMap ℚ K c • up K x := by
  ext r
  simp only [up_apply, smul_apply, smul_eq_mul, map_mul]

lemma up_act (p : G n) (x : V ℚ n) : up K (act ℚ p x) = act K p (up K x) := by
  ext r
  simp only [up_apply, atRow]

lemma up_single (r : Row n) (c : ℚ) :
    up K (Finsupp.single r c) = Finsupp.single r (algebraMap ℚ K c) := by
  simp [up]

lemma up_poly (t : Numbering n) : up K (poly ℚ t) = poly K t := by
  unfold poly alt
  rw [map_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [up_single]
  simp [ε]

lemma up_form (x y : V ℚ n) : form K (up K x) (up K y) = algebraMap ℚ K (form ℚ x y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single r c => rw [up_single, form_single, form_single, up_apply, map_mul]

lemma up_mem {a : Shape n} {x : V ℚ n} (hx : x ∈ S ℚ a) : up K x ∈ S K a := by
  induction hx using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨t, ht, rfl⟩ := hv
    rw [up_poly]
    exact poly_mem K ht
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [up_smul]; exact Submodule.smul_mem _ _ hx

section
variable (a : Shape n) {ι : Type} [Fintype ι] (b : Basis ι ℚ (Sp ℚ a))

def upVec (i : ι) : V K n := up K (inc ℚ a (b i))

lemma up_sum (x : Sp ℚ a) :
    up K (inc ℚ a x) = ∑ i, algebraMap ℚ K (b.repr x i) • upVec K a b i := by
  conv_lhs => rw [← b.sum_repr x]
  rw [map_sum, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, up_smul]; rfl

/-- The matrix of the form in a rational basis is invertible, because the form is positive. -/
lemma gram_det : (Matrix.of fun i j => form ℚ (inc ℚ a (b i)) (inc ℚ a (b j))).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, e⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  apply hv
  let x : Sp ℚ a := ∑ i, v i • b i
  have hx (y : V ℚ n) : form ℚ (inc ℚ a x) y = ∑ i, v i * form ℚ (inc ℚ a (b i)) y := by
    simp only [x, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  have hz (j) : form ℚ (inc ℚ a x) (inc ℚ a (b j)) = 0 := by
    rw [hx]
    exact congrFun e j
  have zero : form ℚ (inc ℚ a x) (inc ℚ a x) = 0 := by
    conv_lhs => arg 2; simp only [x, map_sum, map_smul]
    rw [map_sum]
    exact sum_eq_zero fun j _ => by rw [map_smul, hz, smul_zero]
  have x0 : x = 0 := inc_inj ℚ a ((form_pos _ zero).trans (map_zero _).symm)
  funext i
  have := congrArg (fun y => b.repr y i) x0
  simpa [x, Finsupp.single_apply] using this

/-- A combination of the basis that is perpendicular to the basis is `0`, over `K` too. -/
lemma upVec_perp (c : ι → K) (h : ∀ j, form K (∑ i, c i • upVec K a b i) (upVec K a b j) = 0) :
    c = 0 := by
  have d : (Matrix.of fun i j => form K (upVec K a b i) (upVec K a b j)).det ≠ 0 := by
    have e : (Matrix.of fun i j => form K (upVec K a b i) (upVec K a b j)) =
        (algebraMap ℚ K).mapMatrix (Matrix.of fun i j => form ℚ (inc ℚ a (b i))
          (inc ℚ a (b j))) := by
      ext i j
      exact up_form K _ _
    rw [e, ← RingHom.map_det]
    exact fun h => gram_det a b ((map_eq_zero _).mp h)
  by_contra hc
  apply d
  refine Matrix.exists_vecMul_eq_zero_iff.mp ⟨c, hc, funext fun j => ?_⟩
  refine Eq.trans ?_ (h j)
  rw [map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul, LinearMap.smul_apply]; rfl

lemma upVec_li : LinearIndependent K (upVec K a b) := by
  rw [Fintype.linearIndependent_iff]
  intro c h i
  refine congrFun (upVec_perp K a b c fun j => ?_) i
  rw [h, map_zero, LinearMap.zero_apply]

/-- The vectors of the basis, read in `K`. -/
def upS (i : ι) : Sp K a := ofS K (upVec K a b i) (up_mem K (inc_mem ℚ _))

lemma upS_sum (x : Sp ℚ a) :
    ofS K (up K (inc ℚ a x)) (up_mem K (inc_mem ℚ x)) =
      ∑ i, algebraMap ℚ K (b.repr x i) • upS K a b i := by
  apply inc_inj
  rw [inc_ofS, map_sum]
  simp only [map_smul]
  exact up_sum K a b x

/-- The basis over `K` obtained from a basis over `ℚ`. -/
def upBasis : Basis ι K (Sp K a) := by
  refine Basis.mk (v := upS K a b) (LinearIndependent.of_comp (inc K a) (upVec_li K a b)) ?_
  intro x _
  obtain ⟨t, h⟩ := fills_ex a
  refine Submodule.span_le.mpr ?_ (span_pt K h x)
  rintro _ ⟨p, rfl⟩
  have e : srep K a p (pt K h) = ofS K (up K (inc ℚ a (srep ℚ a p (pt ℚ h))))
      (up_mem K (inc_mem ℚ _)) := by
    apply inc_inj
    rw [inc_srep, inc_ofS, inc_srep, inc_pt, inc_pt, up_act, up_poly]
  change srep K a p (pt K h) ∈ Submodule.span K (Set.range (upS K a b))
  rw [e, upS_sum K a b]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma upBasis_apply (i : ι) : upBasis K a b i = upS K a b i := by
  simp [upBasis]

lemma upBasis_repr (x : Sp ℚ a) (i : ι) :
    (upBasis K a b).repr (ofS K (up K (inc ℚ a x)) (up_mem K (inc_mem ℚ x))) i =
      algebraMap ℚ K (b.repr x i) := by
  rw [upS_sum K a b x]
  simp only [← upBasis_apply]
  rw [Basis.repr_sum_self]
end

/-- No nonzero vector of `S^a` is perpendicular to `S^a`, over every field of characteristic 0. -/
lemma S_perp (a : Shape n) {x : V K n} (hx : x ∈ S K a) (h : ∀ y ∈ S K a, form K x y = 0) :
    x = 0 := by
  let b := finBasis ℚ (Sp ℚ a)
  let c := (upBasis K a b).repr (ofS K x hx)
  have e : x = ∑ i, c i • upVec K a b i := by
    have := congrArg (inc K a) ((upBasis K a b).sum_repr (ofS K x hx))
    rw [map_sum, inc_ofS] at this
    simp only [map_smul, upBasis_apply] at this
    exact this.symm
  have z := upVec_perp K a b c fun j => by
    rw [← e]
    exact h _ (up_mem K (inc_mem ℚ (b j)))
  rw [e, z]
  simp

/-- The dimension is the same over all fields of characteristic `0`. -/
lemma finrank_Sp (a : Shape n) : finrank K (Sp K a) = finrank ℚ (Sp ℚ a) := by
  rw [finrank_eq_card_basis (upBasis K a (finBasis ℚ (Sp ℚ a))), Fintype.card_fin]

/-- The character of `S^a` has rational values that do not depend on the field. -/
lemma char_up (a : Shape n) (p : G n) :
    (srep K a).character p = algebraMap ℚ K ((srep ℚ a).character p) := by
  let b := finBasis ℚ (Sp ℚ a)
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace K (upBasis K a b), LinearMap.trace_eq_matrix_trace ℚ b,
    Matrix.trace, Matrix.trace, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    ← upBasis_repr K a b (srep ℚ a p (b i)) i]
  congr 2
  apply inc_inj
  rw [inc_srep, upBasis_apply, inc_ofS, inc_srep, up_act]
  rfl

end
end Arche.Lessons.Symmetric.Rational
