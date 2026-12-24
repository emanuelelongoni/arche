import Arche.Lessons.IsingModel.Monotone
import Arche.Lessons.IsingModel.Consistent
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Gibbs measures on the infinite grid

The definitions of `prob.ising.gibbs-measures`: local functions, averages with a boundary
condition for local functions on the whole grid, Gibbs measures. The last part of that atom, that
finite boxes satisfy the condition for Gibbs measures, is `boxes`.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Gibbs
open Finset MeasureTheory
open Arche.Lessons.IsingModel.Monotone
open Arche.Lessons.IsingModel.Consistent (cyl cyl_measurable cyl_disjoint)

variable {d : ℕ}

/-- The configurations on the grid. The measurable sets are those of the product. -/
abbrev Conf (d : ℕ) := (Fin d → ℤ) → Bool

/-- `f` depends only on the spins in `A`. -/
def On (A : Finset (Fin d → ℤ)) (f : Conf d → ℝ) : Prop :=
  ∀ σ τ : Conf d, (∀ x ∈ A, σ x = τ x) → f σ = f τ

/-- Local functions. -/
def Local (f : Conf d → ℝ) : Prop := ∃ A, On A f

/-- The configuration that is `τ` on `Λ` and agrees with `η` outside `Λ`. -/
def glue (Λ : Finset (Fin d → ℤ)) (τ : Λ → Bool) (η : Conf d) : Conf d :=
  fun x => if h : x ∈ Λ then τ ⟨x, h⟩ else η x

/-- The average of `f` over the configurations that agree with `η` outside `Λ`. -/
def gav (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) (f : Conf d → ℝ) : ℝ :=
  avg (bc Λ β η) fun τ => f (glue Λ τ η)

/-- The condition of Dobrushin, Lanford and Ruelle. -/
def IsGibbs (β : ℝ) (μ : Measure (Conf d)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ Λ : Finset (Fin d → ℤ), ∀ f, Local f →
    ∫ σ, f σ ∂μ = ∫ η, gav Λ β η f ∂μ

/-! ### Configurations put together -/

lemma glue_in {Λ : Finset (Fin d → ℤ)} (τ : Λ → Bool) (η : Conf d) {x : Fin d → ℤ} (h : x ∈ Λ) :
    glue Λ τ η x = τ ⟨x, h⟩ := by simp [glue, h]

lemma glue_out {Λ : Finset (Fin d → ℤ)} (τ : Λ → Bool) (η : Conf d) {x : Fin d → ℤ} (h : x ∉ Λ) :
    glue Λ τ η x = η x := by simp [glue, h]

@[simp] lemma res_glue (Λ : Finset (Fin d → ℤ)) (τ : Λ → Bool) (η : Conf d) :
    res Λ (glue Λ τ η) = τ := by funext x; simp [res, glue]

@[simp] lemma glue_glue (Λ : Finset (Fin d → ℤ)) (τ τ' : Λ → Bool) (η : Conf d) :
    glue Λ τ (glue Λ τ' η) = glue Λ τ η := by funext x; by_cases h : x ∈ Λ <;> simp [glue, h]

lemma glue_mono {Λ : Finset (Fin d → ℤ)} (η : Conf d) : Monotone fun τ : Λ → Bool => glue Λ τ η := by
  intro τ τ' h x
  by_cases k : x ∈ Λ
  · simp only [glue, k, dite_true]; exact h _
  · simp only [glue, k, dite_false]; exact le_rfl

/-! ### Local functions -/

lemma On.mono {A B : Finset (Fin d → ℤ)} {f : Conf d → ℝ} (hf : On A f) (h : A ⊆ B) : On B f :=
  fun _ _ k => hf _ _ fun x hx => k x (h hx)

/-- The indicator of a cylinder. -/
def ind (A : Finset (Fin d → ℤ)) (ε : A → Bool) (s : Conf d) : ℝ :=
  (cyl A ε).indicator (fun _ => 1) s

lemma ind_on (A : Finset (Fin d → ℤ)) (ε : A → Bool) : On A (ind A ε) := by
  intro σ τ h
  have : σ ∈ cyl A ε ↔ τ ∈ cyl A ε := forall_congr' fun x => by rw [h x x.2]
  by_cases k : τ ∈ cyl A ε
  · rw [ind, ind, Set.indicator_of_mem k, Set.indicator_of_mem (this.2 k)]
  · rw [ind, ind, Set.indicator_of_notMem k, Set.indicator_of_notMem (mt this.1 k)]

/-- A local function is a linear combination of indicators of cylinders. -/
lemma On.eq_sum {A : Finset (Fin d → ℤ)} {f : Conf d → ℝ} (hf : On A f) (s : Conf d) :
    f s = ∑ ε : A → Bool, f (glue A ε plus) * ind A ε s := by
  rw [Finset.sum_eq_single (res A s)]
  · rw [ind, Set.indicator_of_mem (show s ∈ cyl A (res A s) from fun x => rfl), mul_one]
    exact hf _ _ fun x hx => by rw [glue_in _ _ hx]; rfl
  · intro ε _ ne
    rw [ind, Set.indicator_of_notMem, mul_zero]
    exact fun h => ne (funext fun x => (h x).symm)
  · simp

/-- The indicator of a cylinder is a product of factors `(1 + ε_x σ_x) / 2`. -/
lemma ind_prod (A : Finset (Fin d → ℤ)) (ε : A → Bool) (s : Conf d) :
    ind A ε s = ∏ x ∈ A, (1 + sp (glue A ε plus x) * sp (s x)) / 2 := by
  by_cases h : s ∈ cyl A ε
  · rw [ind, Set.indicator_of_mem h, prod_eq_one]
    intro x hx
    rw [glue_in _ _ hx, h ⟨x, hx⟩, sp_mul_self]; norm_num
  · rw [ind, Set.indicator_of_notMem h]
    obtain ⟨x, hx⟩ := not_forall.1 h
    refine (prod_eq_zero x.2 ?_).symm
    rw [glue_in _ _ x.2]
    cases k : ε ⟨x, x.2⟩ <;> cases l : s x <;> simp_all

/-- Multiplied out: the indicator is a linear combination of products of spins. -/
lemma ind_comb (A : Finset (Fin d → ℤ)) (ε : A → Bool) :
    ∃ c : Finset (Fin d → ℤ) → ℝ, ∀ s, ind A ε s = ∑ B ∈ A.powerset, c B * mon s B := by
  refine ⟨fun B => (1 / 2 ^ #A) * ∏ x ∈ B, sp (glue A ε plus x), fun s => ?_⟩
  rw [ind_prod, prod_div_distrib, prod_const, prod_one_add, div_eq_mul_one_div, mul_comm, mul_sum]
  exact sum_congr rfl fun B _ => by rw [prod_mul_distrib, mon]; ring

/-- A local function is a linear combination of products of spins. -/
lemma On.comb {A : Finset (Fin d → ℤ)} {f : Conf d → ℝ} (hf : On A f) :
    ∃ c : Finset (Fin d → ℤ) → ℝ, ∀ s, f s = ∑ B ∈ A.powerset, c B * mon s B := by
  choose c hc using ind_comb A
  refine ⟨fun B => ∑ ε : A → Bool, f (glue A ε plus) * c ε B, fun s => ?_⟩
  rw [hf.eq_sum]
  simp only [hc, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma mon_on (B : Finset (Fin d → ℤ)) : On B fun s : Conf d => mon s B :=
  fun σ τ h => prod_congr rfl fun x hx => by rw [h x hx]

/-- Local functions take finitely many values. -/
lemma Local.finite {f : Conf d → ℝ} (hf : Local f) : (Set.range f).Finite := by
  obtain ⟨A, hA⟩ := hf
  refine (Set.finite_range fun ε : A → Bool => f (glue A ε plus)).subset ?_
  rintro _ ⟨s, rfl⟩
  exact ⟨res A s, hA _ _ fun x hx => by rw [glue_in _ _ hx]; rfl⟩

/-- Local functions are measurable. -/
lemma Local.measurable {f : Conf d → ℝ} (hf : Local f) : Measurable f := by
  obtain ⟨A, hA⟩ := hf
  rw [funext hA.eq_sum]
  exact Finset.measurable_sum _ fun ε _ =>
    (measurable_const.indicator (cyl_measurable A ε)).const_mul _

lemma Local.integrable {f : Conf d → ℝ} (hf : Local f) (μ : Measure (Conf d))
    [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C, hC⟩ := (hf.finite.image fun x => ‖x‖).bddAbove
  exact .of_bound hf.measurable.aestronglyMeasurable C
    (.of_forall fun s => hC ⟨_, ⟨s, rfl⟩, rfl⟩)

lemma integral_ind (μ : Measure (Conf d)) (A : Finset (Fin d → ℤ)) (ε : A → Bool) :
    ∫ s, ind A ε s ∂μ = μ.real (cyl A ε) := by
  unfold ind; rw [integral_indicator_const _ (cyl_measurable A ε), smul_eq_mul, mul_one]

/-! ### The averages -/

/-- The average is linear. -/
lemma gav_sum (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) {ι : Type*} (S : Finset ι)
    (c : ι → ℝ) (F : ι → Conf d → ℝ) :
    gav Λ β η (fun s => ∑ i ∈ S, c i * F i s) = ∑ i ∈ S, c i * gav Λ β η (F i) := by
  simp only [gav, avg, sum_mul, mul_div_assoc', mul_sum, ← sum_div]
  rw [sum_comm]
  exact congrArg (· / _) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma gav_one (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) : gav Λ β η (fun _ => 1) = 1 := by
  rw [gav, avg]; simp only [one_mul]; exact div_self (part_pos _).ne'

lemma gav_nonneg (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) {f : Conf d → ℝ}
    (h : ∀ s, 0 ≤ f s) : 0 ≤ gav Λ β η f :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (h _) (weight_pos _ _).le) (part_pos _).le

/-- For a product of spins in `Λ` this is the average of the finite model. -/
lemma gav_mon {Λ B : Finset (Fin d → ℤ)} (h : B ⊆ Λ) (β : ℝ) (η : Conf d) :
    gav Λ β η (fun s => mon s B) = avg (bc Λ β η) fun σ => mon σ (inside Λ B) := by
  rw [gav]; congr 1; funext τ
  rw [mon, ← mon_res h, res_glue]

/-- The interaction depends only on the boundary spins at neighbours of `Λ`. -/
lemma bc_congr {Λ : Finset (Fin d → ℤ)} (β : ℝ) {η η' : Conf d}
    (h : ∀ x ∈ Λ.biUnion nbs \ Λ, η x = η' x) : bc Λ β η = bc Λ β η' := by
  unfold bc; congr 1; funext x; congr 1
  refine sum_congr rfl fun y hy => ?_
  rw [mem_filter] at hy
  rw [h y (mem_sdiff.2 ⟨mem_biUnion.2 ⟨x, x.2, hy.1⟩, hy.2⟩)]

/-- As a function of the boundary condition the average is again local. It depends only on the
spins in `A \ Λ` and at the neighbours of `Λ` outside `Λ`. -/
lemma gav_on {A : Finset (Fin d → ℤ)} {f : Conf d → ℝ} (hf : On A f) (Λ : Finset (Fin d → ℤ))
    (β : ℝ) : On (A \ Λ ∪ Λ.biUnion nbs \ Λ) fun η => gav Λ β η f := by
  intro η η' h
  have e (τ : Λ → Bool) : f (glue Λ τ η) = f (glue Λ τ η') := hf _ _ fun x hx => by
    by_cases k : x ∈ Λ
    · rw [glue_in _ _ k, glue_in _ _ k]
    · rw [glue_out _ _ k, glue_out _ _ k, h x (mem_union_left _ (mem_sdiff.2 ⟨hx, k⟩))]
  simp only [gav, bc_congr β fun x hx => h x (mem_union_right _ hx), e]

lemma Local.gav {f : Conf d → ℝ} (hf : Local f) (Λ : Finset (Fin d → ℤ)) (β : ℝ) :
    Local fun η => gav Λ β η f := ⟨_, gav_on hf.choose_spec Λ β⟩

/-! ### Finite boxes satisfy the same condition -/

/-- The exponent for `Λ`, where the spins of `s` outside `Λ` are the boundary condition. -/
def En (Λ : Finset (Fin d → ℤ)) (β : ℝ) (s : Conf d) : ℝ :=
  (∑ x ∈ Λ, ∑ y ∈ Λ, a β x y * sp (s x) * sp (s y)) / 2 +
    ∑ x ∈ Λ, ∑ y ∈ (nbs x).filter (· ∉ Λ), a β x y * sp (s x) * sp (s y)

lemma weight_glue (Λ : Finset (Fin d → ℤ)) (β : ℝ) (τ : Λ → Bool) (η : Conf d) :
    weight (bc Λ β η) τ = Real.exp (En Λ β (glue Λ τ η)) := by
  rw [bc, weight_ising, En]
  congr 2
  · congr 1
    rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_coe_sort Λ, sum_erase _ (by rw [ite_eq_right fun h => h.ne rfl]; ring)]
    exact sum_congr rfl fun y _ => by rw [glue_in _ _ x.2, glue_in _ _ y.2, a]
  · rw [← sum_coe_sort Λ]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_filter, mem_nbs] at hy
    rw [glue_in _ _ x.2, glue_out _ _ hy.2, a, ite_eq_left hy.1]; ring

/-- The part of the exponent for `Λ'` that depends only on the spins outside `Λ`. -/
def rest (Λ Λ' : Finset (Fin d → ℤ)) (β : ℝ) (s : Conf d) : ℝ :=
  (∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ' \ Λ, a β x y * sp (s x) * sp (s y)) / 2 +
    ∑ x ∈ Λ' \ Λ, ∑ y ∈ (nbs x).filter (· ∉ Λ'), a β x y * sp (s x) * sp (s y)

/-- The weight for `Λ'` is a product of two factors. -/
lemma En_split {Λ Λ' : Finset (Fin d → ℤ)} (sub : Λ ⊆ Λ') (β : ℝ) (s : Conf d) :
    En Λ' β s = En Λ β s + rest Λ Λ' β s := by
  have cut (f : (Fin d → ℤ) → ℝ) : ∑ x ∈ Λ', f x = ∑ x ∈ Λ' \ Λ, f x + ∑ x ∈ Λ, f x :=
    (sum_sdiff sub).symm
  have field (x : Fin d → ℤ) :
      ∑ y ∈ (nbs x).filter (· ∉ Λ), a β x y * sp (s x) * sp (s y) =
      ∑ y ∈ (nbs x).filter (· ∉ Λ'), a β x y * sp (s x) * sp (s y) +
        ∑ y ∈ Λ' \ Λ, a β x y * sp (s x) * sp (s y) := by
    have : (nbs x).filter (· ∉ Λ) = (nbs x).filter (· ∉ Λ') ∪ (Λ' \ Λ).filter (Nb x) := by
      ext y
      simp only [mem_filter, mem_union, mem_nbs, mem_sdiff]
      have := @sub y
      tauto
    rw [this, sum_union]
    · congr 1
      rw [sum_filter]
      exact sum_congr rfl fun y _ => by by_cases h : Nb x y <;> simp [h, a]
    · rw [disjoint_left]
      intro y h k
      exact (mem_filter.mp h).2 (mem_sdiff.mp (mem_filter.mp k).1).1
  have swap : ∑ x ∈ Λ' \ Λ, ∑ y ∈ Λ, a β x y * sp (s x) * sp (s y) =
      ∑ x ∈ Λ, ∑ y ∈ Λ' \ Λ, a β x y * sp (s x) * sp (s y) := by
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [a_symm]; ring
  rw [En, En, rest]
  simp only [cut, sum_add_distrib, field, swap]
  ring

lemma rest_glue {Λ Λ' : Finset (Fin d → ℤ)} (sub : Λ ⊆ Λ') (β : ℝ) (τ : Λ → Bool) (s : Conf d) :
    rest Λ Λ' β (glue Λ τ s) = rest Λ Λ' β s := by
  have e {x : Fin d → ℤ} (h : x ∈ Λ' \ Λ) : glue Λ τ s x = s x := glue_out _ _ (mem_sdiff.1 h).2
  unfold rest
  congr 1
  · congr 1
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by rw [e hx, e hy]
  · refine sum_congr rfl fun x hx => ?_
    exact sum_congr rfl fun y hy => by
      rw [e hx, glue_out _ _ fun k => (mem_filter.1 hy).2 (sub k)]

/-- The configurations on `Λ'` are grouped by their spins in `Λ' \ Λ`. -/
lemma group {Λ Λ' : Finset (Fin d → ℤ)} (sub : Λ ⊆ Λ') (ζ : Conf d) (G : Conf d → ℝ) :
    ∑ σ : Λ' → Bool, G (glue Λ' σ ζ) =
      ∑ ρ : ↥(Λ' \ Λ) → Bool, ∑ τ : Λ → Bool, G (glue Λ τ (glue (Λ' \ Λ) ρ ζ)) := by
  rw [← Fintype.sum_prod_type']
  symm
  have key (q : (↥(Λ' \ Λ) → Bool) × (Λ → Bool)) : glue Λ' (res Λ' (glue Λ q.2 (glue (Λ' \ Λ) q.1 ζ))) ζ =
      glue Λ q.2 (glue (Λ' \ Λ) q.1 ζ) := by
    funext x
    by_cases h : x ∈ Λ'
    · rw [glue_in _ _ h]; rfl
    · rw [glue_out _ _ h, glue_out _ _ fun k => h (sub k), glue_out _ _ fun k => h (mem_sdiff.1 k).1]
  refine Fintype.sum_bijective (fun q => res Λ' (glue Λ q.2 (glue (Λ' \ Λ) q.1 ζ))) ⟨?_, ?_⟩ _ _
    fun q => by rw [key]
  · intro q q' h
    have h' : glue Λ q.2 (glue (Λ' \ Λ) q.1 ζ) = glue Λ q'.2 (glue (Λ' \ Λ) q'.1 ζ) := by
      rw [← key q, ← key q']; exact congrArg (glue Λ' · ζ) h
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · have := congrFun h' x
      rwa [glue_out _ _ (mem_sdiff.1 x.2).2, glue_out _ _ (mem_sdiff.1 x.2).2, glue_in _ _ x.2,
        glue_in _ _ x.2] at this
    · have := congrFun h' x
      rwa [glue_in _ _ x.2, glue_in _ _ x.2] at this
  · intro σ
    refine ⟨(fun x => σ ⟨x, (mem_sdiff.1 x.2).1⟩, fun x => σ ⟨x, sub x.2⟩), funext fun x => ?_⟩
    by_cases h : x.1 ∈ Λ
    · simp [res, glue, h]
    · simp [res, glue, h]

/-- The last part of `prob.ising.gibbs-measures`: finite boxes satisfy the condition for Gibbs
measures. It holds for every function `f`. -/
theorem boxes {Λ Λ' : Finset (Fin d → ℤ)} (sub : Λ ⊆ Λ') (β : ℝ) (ζ : Conf d) (f : Conf d → ℝ) :
    gav Λ' β ζ f = gav Λ' β ζ fun η => gav Λ β η f := by
  rw [gav, gav, avg, avg]
  congr 1
  simp only [weight_glue]
  rw [group sub ζ fun s => f s * Real.exp (En Λ' β s),
    group sub ζ fun s => gav Λ β s f * Real.exp (En Λ' β s)]
  -- in each group the average of `f` is the average for `Λ`
  refine sum_congr rfl fun ρ _ => ?_
  generalize glue (Λ' \ Λ) ρ ζ = η
  have same (τ : Λ → Bool) : gav Λ β (glue Λ τ η) f = gav Λ β η f := by
    have out (x) (hx : x ∉ Λ) : glue Λ τ η x = η x := glue_out _ _ hx
    simp only [gav, glue_glue, bc_congr β fun x hx => out x (mem_sdiff.1 hx).2]
  simp only [same, En_split sub, rest_glue sub, Real.exp_add, ← weight_glue, ← mul_assoc,
    ← sum_mul]
  rw [← mul_sum, gav, avg]
  exact congrArg (· * _) (div_mul_cancel₀ _ (part_pos (bc Λ β η)).ne').symm

end Arche.Lessons.IsingModel.Gibbs
