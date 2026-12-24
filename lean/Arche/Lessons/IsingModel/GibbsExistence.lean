import Arche.Lessons.IsingModel.Gibbs
import Arche.Lessons.IsingModel.Magnetisation

/-!
# The plus measure and the minus measure

The limits of the averages for growing boxes with plus boundary conditions exist for products of
spins, by monotonicity, so for all local functions. They are the integrals of exactly one measure.
It is a Gibbs measure, and it does not change under translations.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.GibbsExistence
open Finset MeasureTheory Filter Topology
open Arche.Lessons.IsingModel.Monotone Arche.Lessons.IsingModel.Gibbs
open Arche.Lessons.IsingModel.Magnetisation (cube mem_cube cube_mono)
open Arche.Lessons.IsingModel.Consistent (cyl cyl_measurable cyl_disjoint Fits Extends)

variable {d : ℕ}

/-- `μ` is a probability measure, and its integrals of local functions are the limits of the
averages for growing boxes with the boundary condition `η`. -/
def IsLimit (β : ℝ) (η : Conf d) (μ : Measure (Conf d)) : Prop :=
  IsProbabilityMeasure μ ∧
    ∀ f, Local f → Tendsto (fun n => gav (cube d n) β η f) atTop (𝓝 (∫ s, f s ∂μ))

lemma exists_cube (A : Finset (Fin d → ℤ)) : ∃ n, A ⊆ cube d n := by
  refine ⟨A.sup fun x => univ.sup fun i => (x i).natAbs, fun x hx => mem_cube.2 fun i => ?_⟩
  have h1 : (x i).natAbs ≤ univ.sup fun i => (x i).natAbs :=
    le_sup (f := fun i => (x i).natAbs) (mem_univ i)
  have h2 := le_sup (f := fun x : Fin d → ℤ => univ.sup fun i => (x i).natAbs) hx
  have := h1.trans h2
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

/-! ### Step 1: limits exist -/

/-- Averages of products of spins do not increase with the set. -/
lemma mon_anti {β : ℝ} (hβ : 0 ≤ β) {B Λ Λ' : Finset (Fin d → ℤ)} (h : B ⊆ Λ) (sub : Λ ⊆ Λ') :
    gav Λ' β plus (fun s => mon s B) ≤ gav Λ β plus fun s => mon s B := by
  rw [gav_mon h, gav_mon (h.trans sub)]
  exact (monotone B Λ h β hβ).1 Λ' sub

lemma mon_nonneg {β : ℝ} (hβ : 0 ≤ β) {B Λ : Finset (Fin d → ℤ)} (h : B ⊆ Λ) :
    0 ≤ gav Λ β plus fun s => mon s B := by
  rw [gav_mon h]
  exact (Griffiths.certificate _ (fun C _ => bc_nonneg Λ hβ C) _ ∅).1

lemma mon_limit {β : ℝ} (hβ : 0 ≤ β) (B : Finset (Fin d → ℤ)) :
    ∃ l, Tendsto (fun n => gav (cube d n) β plus fun s => mon s B) atTop (𝓝 l) := by
  obtain ⟨N, hN⟩ := exists_cube B
  have big (n : ℕ) : B ⊆ cube d (n + N) := hN.trans (cube_mono d (by omega))
  have anti : Antitone fun n => gav (cube d (n + N)) β plus fun s => mon s B :=
    fun m n h => mon_anti hβ (big m) (cube_mono d (by omega))
  exact ⟨_, (tendsto_add_atTop_iff_nat N).1 (tendsto_atTop_ciInf anti
    ⟨0, by rintro _ ⟨n, rfl⟩; exact mon_nonneg hβ (big n)⟩)⟩

/-- The limit `L(f)`. -/
def L (β : ℝ) (f : Conf d → ℝ) : ℝ := limUnder atTop fun n => gav (cube d n) β plus f

/-- Step 1. -/
lemma limit {β : ℝ} (hβ : 0 ≤ β) {f : Conf d → ℝ} (hf : Local f) :
    Tendsto (fun n => gav (cube d n) β plus f) atTop (𝓝 (L β f)) := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨c, hc⟩ := hA.comb
  choose l hl using mon_limit (d := d) hβ
  refine tendsto_nhds_limUnder ⟨∑ B ∈ A.powerset, c B * l B, ?_⟩
  rw [funext hc]
  simp only [gav_sum]
  exact tendsto_finsetSum _ fun B _ => (hl B).const_mul _

/-! ### Step 2: a measure -/

lemma ind_local (A : Finset (Fin d → ℤ)) (ε : A → Bool) : Local (ind A ε) := ⟨A, ind_on A ε⟩

open Classical in
/-- The indicator of a cylinder is the sum of the indicators of the extensions. -/
lemma ind_extend {A B : Finset (Fin d → ℤ)} (h : A ⊆ B) (ε : A → Bool) (s : Conf d) :
    ind A ε s = ∑ ε' with Extends h ε ε', 1 * ind B ε' s := by
  have other {ε' : B → Bool} (ne : ε' ≠ res B s) : ind B ε' s = 0 :=
    Set.indicator_of_notMem (fun k => ne (funext fun x => (k x).symm)) _
  have self : ind B (res B s) s = 1 := Set.indicator_of_mem (fun _ => rfl) _
  by_cases k : s ∈ cyl A ε
  · rw [sum_eq_single_of_mem (res B s) (mem_filter.2 ⟨mem_univ _, fun x => k x⟩)
      fun ε' _ ne => by rw [other ne, mul_zero], self, mul_one]
    exact Set.indicator_of_mem k _
  · rw [sum_eq_zero fun ε' he => ?_]
    · exact Set.indicator_of_notMem k _
    · rw [other, mul_zero]
      rintro rfl
      exact k fun x => (mem_filter.1 he).2 x

/-- The limits of the probabilities fit together. -/
lemma fits {β : ℝ} (hβ : 0 ≤ β) : Fits fun (A : Finset (Fin d → ℤ)) ε => L β (ind A ε) := by
  classical
  have add {A : Finset (Fin d → ℤ)} (S : Finset (A → Bool)) {f : Conf d → ℝ} (hf : Local f)
      (h : ∀ s, f s = ∑ ε ∈ S, 1 * ind A ε s) : L β f = ∑ ε ∈ S, L β (ind A ε) := by
    refine tendsto_nhds_unique (limit hβ hf) ?_
    rw [funext h]
    simp only [gav_sum]
    simp only [one_mul]
    exact tendsto_finsetSum _ fun ε _ => limit hβ (ind_local A ε)
  have unit (A : Finset (Fin d → ℤ)) (one : On A fun _ : Conf d => (1 : ℝ)) :
      L β (fun _ : Conf d => 1) = 1 := by
    refine tendsto_nhds_unique (limit hβ ⟨A, one⟩) ?_
    simp only [gav_one]; exact tendsto_const_nhds
  refine ⟨fun A ε => ?_, fun A => ?_, fun A B h ε => ?_⟩
  · exact ge_of_tendsto' (limit hβ (ind_local A ε)) fun n =>
      gav_nonneg _ _ _ fun s => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have one : On A fun _ : Conf d => (1 : ℝ) := fun _ _ _ => rfl
    have key : ∑ ε : A → Bool, L β (ind A ε) = 1 := by
      rw [← add univ ⟨A, one⟩ fun s => by simpa using one.eq_sum s]
      exact unit A one
    convert key
  · have key := add (A := B) _ (ind_local A ε) fun s => ind_extend h ε s
    convert key

/-- The integral of a local function is determined by the values on the cylinders. -/
lemma integral_local (μ : Measure (Conf d)) [IsFiniteMeasure μ] {A : Finset (Fin d → ℤ)}
    {f : Conf d → ℝ} (hf : On A f) :
    ∫ s, f s ∂μ = ∑ ε : A → Bool, f (glue A ε plus) * μ.real (cyl A ε) := by
  simp only [← integral_ind, ← integral_const_mul]
  rw [← integral_finsetSum _ fun ε _ => ((ind_local A ε).integrable μ).const_mul _]
  exact integral_congr_ae (.of_forall hf.eq_sum)

/-- Finite measures with the same integrals of local functions are equal. -/
lemma ext_local {μ ν : Measure (Conf d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f, Local f → ∫ s, f s ∂μ = ∫ s, f s ∂ν) : μ = ν := by
  refine Consistent.unique fun A ε => ?_
  have := h _ (ind_local A ε)
  rw [integral_ind, integral_ind] at this
  exact (measureReal_eq_measureReal_iff).1 this

/-- Step 2: there is a measure with these limits as integrals. -/
lemma exists_plus (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ∃ μ : Measure (Conf d), IsLimit β plus μ := by
  obtain ⟨μ, hμ, -⟩ := (Consistent.consistent (Fin d → ℤ)).2 _ (fits (d := d) hβ)
  have prob : IsProbabilityMeasure μ := ⟨by
    have := hμ ∅ fun _ => true
    rw [show cyl ∅ (fun _ => true) = (Set.univ : Set (Conf d)) by ext; simp [cyl]] at this
    have total := (fits (d := d) hβ).total ∅
    rw [Fintype.sum_unique] at total
    rw [this, ← ENNReal.ofReal_one, ← total]
    congr 3; exact Subsingleton.elim _ _⟩
  refine ⟨μ, prob, fun f hf => ?_⟩
  obtain ⟨A, hA⟩ := hf
  have real (ε : A → Bool) : μ.real (cyl A ε) = L β (ind A ε) := by
    rw [measureReal_def, hμ, ENNReal.toReal_ofReal ((fits hβ).nonneg A ε)]
  rw [integral_local μ hA]
  simp only [real]
  refine (tendsto_finsetSum univ fun ε _ =>
    (limit hβ (ind_local A ε)).const_mul (f (glue A ε plus))).congr fun n => ?_
  rw [← gav_sum]
  exact congrArg (gav _ _ _) (funext hA.eq_sum).symm

/-- Step 2: there is only one such measure. -/
lemma IsLimit.unique {β : ℝ} {η : Conf d} {μ ν : Measure (Conf d)} (h : IsLimit β η μ)
    (k : IsLimit β η ν) : ν = μ := by
  have := h.1; have := k.1
  exact ext_local fun f hf => tendsto_nhds_unique (k.2 f hf) (h.2 f hf)

/-! ### Step 3: the condition for Gibbs measures -/

lemma IsLimit.gibbs {β : ℝ} {η : Conf d} {μ : Measure (Conf d)} (h : IsLimit β η μ) :
    IsGibbs β μ := by
  refine ⟨h.1, fun Λ f hf => ?_⟩
  refine tendsto_nhds_unique (h.2 f hf) ((h.2 _ (hf.gav Λ β)).congr' ?_)
  obtain ⟨N, hN⟩ := exists_cube Λ
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (boxes (hN.trans (cube_mono d hn)) β η f).symm

/-! ### Step 4: minus, and translations -/

lemma gav_eq (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) (f : Conf d → ℝ) :
    gav Λ β η f = (∑ τ : Λ → Bool, f (glue Λ τ η) * Real.exp (En Λ β (glue Λ τ η))) /
      ∑ τ : Λ → Bool, Real.exp (En Λ β (glue Λ τ η)) := by
  rw [gav, avg, part]; simp only [weight_glue]

/-- All spins change their signs. -/
def neg (s : Conf d) : Conf d := fun x => !s x

lemma neg_measurable : Measurable (neg (d := d)) :=
  measurable_pi_iff.2 fun x => (measurable_of_countable not).comp (measurable_pi_apply x)

lemma gav_neg (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) (f : Conf d → ℝ) :
    gav Λ β (neg η) f = gav Λ β η fun s => f (neg s) := by
  have g (τ : Λ → Bool) : glue Λ (fun x => !τ x) (neg η) = neg (glue Λ τ η) := by
    funext x; by_cases h : x ∈ Λ <;> simp [glue, neg, h]
  have e (s : Conf d) : En Λ β (neg s) = En Λ β s := by simp [En, neg]
  have inv : Function.Involutive fun (τ : Λ → Bool) x => !τ x := fun τ => by simp
  have flip (F : Conf d → ℝ) :
      ∑ τ : Λ → Bool, F (glue Λ τ (neg η)) = ∑ τ : Λ → Bool, F (neg (glue Λ τ η)) := by
    rw [← inv.bijective.sum_comp fun τ => F (glue Λ τ (neg η))]
    simp only [g]
  rw [gav_eq, gav_eq, flip fun s => f s * Real.exp (En Λ β s), flip fun s => Real.exp (En Λ β s)]
  simp only [e]

lemma local_neg {f : Conf d → ℝ} (hf : Local f) : Local fun s => f (neg s) := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A, fun σ τ h => hA _ _ fun x hx => by rw [neg, h x hx, neg]⟩

/-- The image of the plus measure under the change of all signs is the minus measure. -/
lemma IsLimit.minus {β : ℝ} {μ : Measure (Conf d)} (h : IsLimit β plus μ) :
    IsLimit β minus (μ.map neg) := by
  have := h.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff neg_measurable.aemeasurable).2 this, fun f hf => ?_⟩
  rw [integral_map neg_measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  have e : (IsingModel.minus : Conf d) = neg plus := rfl
  simp only [e, gav_neg]
  exact h.2 _ (local_neg hf)

/-- The configuration moved by `v`. -/
def shift (v : Fin d → ℤ) (s : Conf d) : Conf d := fun x => s (x + v)

lemma shift_measurable (v : Fin d → ℤ) : Measurable (shift v) :=
  measurable_pi_iff.2 fun x => measurable_pi_apply (x + v)

/-- The set `Λ + v`. -/
def move (v : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  Λ.map (addRightEmbedding v)

@[simp] lemma add_mem_move {v x : Fin d → ℤ} {Λ : Finset (Fin d → ℤ)} :
    x + v ∈ move v Λ ↔ x ∈ Λ := by simp [move]

lemma mem_move {v x : Fin d → ℤ} {Λ : Finset (Fin d → ℤ)} : x ∈ move v Λ ↔ x - v ∈ Λ := by
  have := add_mem_move (v := v) (x := x - v) (Λ := Λ)
  rwa [sub_add_cancel] at this

lemma mon_shift (v : Fin d → ℤ) (B : Finset (Fin d → ℤ)) (s : Conf d) :
    mon (shift v s) B = mon s (move v B) := by simp [mon, move, shift]

lemma nb_add (v x y : Fin d → ℤ) : Nb (x + v) (y + v) ↔ Nb x y := by simp [Nb]

lemma En_move (v : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) (β : ℝ) (s : Conf d) :
    En (move v Λ) β s = En Λ β (shift v s) := by
  have out (x : Fin d → ℤ) : (nbs (x + v)).filter (· ∉ move v Λ) =
      move v ((nbs x).filter (· ∉ Λ)) := by
    ext y
    obtain ⟨y, rfl⟩ : ∃ z, y = z + v := ⟨y - v, (sub_add_cancel _ _).symm⟩
    simp [nb_add]
  have sums (M : Finset (Fin d → ℤ)) (F : (Fin d → ℤ) → ℝ) :
      ∑ x ∈ move v M, F x = ∑ x ∈ M, F (x + v) := by simp [move]
  simp only [En, sums, out, a, nb_add, shift]

/-- The averages for `Λ + v` are those for `Λ` of the translated functions. -/
lemma gav_move (v : Fin d → ℤ) (Λ : Finset (Fin d → ℤ)) (β : ℝ) (η : Conf d) (f : Conf d → ℝ) :
    gav (move v Λ) β η (fun s => f (shift v s)) = gav Λ β (shift v η) f := by
  let r : (move v Λ → Bool) → Λ → Bool := fun τ x => τ ⟨x + v, add_mem_move.2 x.2⟩
  have g (τ : move v Λ → Bool) : shift v (glue (move v Λ) τ η) = glue Λ (r τ) (shift v η) := by
    funext x; by_cases h : x ∈ Λ <;> simp [glue, shift, h, r]
  have bij : Function.Bijective r := by
    constructor
    · intro τ τ' h
      funext ⟨y, hy⟩
      obtain ⟨y, rfl⟩ : ∃ z, y = z + v := ⟨y - v, (sub_add_cancel _ _).symm⟩
      exact congrFun h ⟨y, add_mem_move.1 hy⟩
    · intro τ
      refine ⟨fun y => τ ⟨y - v, mem_move.1 y.2⟩, funext fun x => ?_⟩
      simp [r]
  rw [gav_eq, gav_eq]
  congr 1
  · exact Fintype.sum_bijective _ bij _ _ fun τ => by rw [En_move, g]
  · exact Fintype.sum_bijective _ bij _ _ fun τ => by rw [En_move, g]

/-- A product of spins and its translate have the same integral. -/
lemma mon_invariant {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Conf d)} (h : IsLimit β plus μ)
    (v : Fin d → ℤ) (B : Finset (Fin d → ℤ)) :
    ∫ s, mon s (move v B) ∂μ = ∫ s, mon s B ∂μ := by
  -- `k` is the largest absolute value of the coordinates of `v`
  set k := univ.sup fun i => (v i).natAbs
  have hk (i : Fin d) : |v i| ≤ k := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast le_sup (f := fun i => (v i).natAbs) (mem_univ i)
  have low (n : ℕ) : cube d n ⊆ move v (cube d (n + k)) := fun x hx => by
    refine mem_move.2 (mem_cube.2 fun i => ?_)
    have h1 := mem_cube.1 hx i
    have h2 := hk i
    rw [Pi.sub_apply]; push_cast
    rw [abs_le] at *; omega
  have high (n : ℕ) : move v (cube d (n + k)) ⊆ cube d (n + (k + k)) := fun x hx => by
    refine mem_cube.2 fun i => ?_
    have h1 := mem_cube.1 (mem_move.1 hx) i
    have h2 := hk i
    rw [Pi.sub_apply] at h1; push_cast at *
    rw [abs_le] at *; omega
  obtain ⟨N, hN⟩ := exists_cube (move v B)
  have moved := h.2 _ ⟨_, mon_on (move v B)⟩
  have fixed := (h.2 _ ⟨_, mon_on B⟩).comp (tendsto_add_atTop_nat k)
  refine tendsto_nhds_unique ?_ fixed
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (moved.comp (tendsto_add_atTop_nat (k + k))) moved ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop N] with n hn
    have b : move v B ⊆ cube d n := hN.trans (cube_mono d hn)
    have e := gav_move v (cube d (n + k)) β plus fun s => mon s B
    simp only [mon_shift] at e
    rw [show shift v plus = (plus : Conf d) from rfl] at e
    simp only [Function.comp_apply]
    rw [← e]
  · exact mon_anti hβ (b.trans (low n)) (high n)
  · exact mon_anti hβ b (low n)

/-- The plus measure does not change under translations. -/
lemma plus_invariant {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Conf d)} (h : IsLimit β plus μ)
    (v : Fin d → ℤ) : μ.map (shift v) = μ := by
  have := h.1
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) (shift_measurable v).aemeasurable).2 this
  refine ext_local fun f hf => ?_
  rw [integral_map (shift_measurable v).aemeasurable hf.measurable.aestronglyMeasurable]
  obtain ⟨A, hA⟩ := hf
  obtain ⟨c, hc⟩ := hA.comb
  have int (B : Finset (Fin d → ℤ)) : Integrable (fun s : Conf d => mon s B) μ :=
    Local.integrable ⟨B, mon_on B⟩ μ
  simp only [hc, mon_shift]
  rw [integral_finsetSum _ fun B _ => (int _).const_mul _,
    integral_finsetSum _ fun B _ => (int _).const_mul _]
  simp only [integral_const_mul, mon_invariant hβ h]

lemma minus_invariant {β : ℝ} (hβ : 0 ≤ β) {μ : Measure (Conf d)} (h : IsLimit β plus μ)
    (v : Fin d → ℤ) : (μ.map neg).map (shift v) = μ.map neg := by
  rw [Measure.map_map (shift_measurable v) neg_measurable,
    show shift v ∘ neg = neg ∘ shift v from rfl,
    ← Measure.map_map neg_measurable (shift_measurable v), plus_invariant hβ h]

open Classical in
/-- The plus measure `μ⁺` (for `β ≥ 0`). -/
def muPlus (d : ℕ) (β : ℝ) : Measure (Conf d) :=
  if h : ∃ μ : Measure (Conf d), IsLimit β plus μ then h.choose else 0

open Classical in
/-- The minus measure `μ⁻` (for `β ≥ 0`). -/
def muMinus (d : ℕ) (β : ℝ) : Measure (Conf d) :=
  if h : ∃ μ : Measure (Conf d), IsLimit β minus μ then h.choose else 0

lemma muPlus_limit (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) : IsLimit β plus (muPlus d β) := by
  rw [muPlus, dite_eq_left (exists_plus d hβ)]; exact (exists_plus d hβ).choose_spec

lemma muMinus_limit (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) : IsLimit β minus (muMinus d β) := by
  have h : ∃ μ : Measure (Conf d), IsLimit β minus μ := ⟨_, (muPlus_limit d hβ).minus⟩
  rw [muMinus, dite_eq_left h]; exact h.choose_spec

lemma muMinus_eq (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) : muMinus d β = (muPlus d β).map neg :=
  (muPlus_limit d hβ).minus.unique (muMinus_limit d hβ)

/-- `prob.ising.gibbs-existence.proof`. For `β ≥ 0` the limits for growing boxes with plus
boundary conditions are the integrals of the Gibbs measure `muPlus d β` and of no other
probability measure; the same for minus boundary conditions; the two measures are exchanged by the
change of all signs, and they do not change under translations. -/
theorem existence (d : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (IsGibbs β (muPlus d β) ∧
      (∀ f, Local f → Tendsto (fun n => gav (cube d n) β plus f) atTop
        (𝓝 (∫ s, f s ∂muPlus d β))) ∧
      ∀ ν : Measure (Conf d), IsProbabilityMeasure ν →
        (∀ f, Local f → Tendsto (fun n => gav (cube d n) β plus f) atTop (𝓝 (∫ s, f s ∂ν))) →
        ν = muPlus d β) ∧
    (IsGibbs β (muMinus d β) ∧
      (∀ f, Local f → Tendsto (fun n => gav (cube d n) β minus f) atTop
        (𝓝 (∫ s, f s ∂muMinus d β))) ∧
      ∀ ν : Measure (Conf d), IsProbabilityMeasure ν →
        (∀ f, Local f → Tendsto (fun n => gav (cube d n) β minus f) atTop (𝓝 (∫ s, f s ∂ν))) →
        ν = muMinus d β) ∧
    (∀ f, Local f → ∫ s, f s ∂muMinus d β = ∫ s, f (neg s) ∂muPlus d β) ∧
    ∀ v : Fin d → ℤ, (muPlus d β).map (shift v) = muPlus d β ∧
      (muMinus d β).map (shift v) = muMinus d β := by
  have p := muPlus_limit d hβ
  have m := muMinus_limit d hβ
  refine ⟨⟨p.gibbs, p.2, fun ν h k => p.unique ⟨h, k⟩⟩, ⟨m.gibbs, m.2, fun ν h k => m.unique ⟨h, k⟩⟩,
    fun f hf => ?_, fun v => ⟨plus_invariant hβ p v, ?_⟩⟩
  · rw [muMinus_eq d hβ,
      integral_map neg_measurable.aemeasurable hf.measurable.aestronglyMeasurable]
  · rw [muMinus_eq d hβ]; exact minus_invariant hβ p v

end Arche.Lessons.IsingModel.GibbsExistence
