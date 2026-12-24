import Arche.Lessons.Mechanics.Flow
import Arche.Lessons.Mechanics.Global
import Mathlib.Tactic

/-!
Poisson brackets: the rate of change along a motion, Jacobi's identity, and the bracket of two
conserved quantities.
-/

open Set Filter Topology

namespace Arche.Lessons.Mechanics.Poisson

open Shared Solutions Global Arche.Lessons.Mechanics.Flow

variable {n : ℕ}

/-- `{f, g} = ∑ (∂f/∂q_j ∂g/∂p_j - ∂f/∂p_j ∂g/∂q_j)`. -/
noncomputable def bracket (f g : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) : ℝ :=
  ∑ j, (fderiv ℝ f x (Pi.single (.inl j) 1) * fderiv ℝ g x (Pi.single (.inr j) 1) -
    fderiv ℝ f x (Pi.single (.inr j) 1) * fderiv ℝ g x (Pi.single (.inl j) 1))

/-- `y` solves Hamilton's equations `q' = H_p`, `p' = -H_q` in `U` on the interval `I`. -/
def Solves (H : (Ix n → ℝ) → ℝ) (U : Set (Ix n → ℝ)) (I : Set ℝ) (y : ℝ → Ix n → ℝ) : Prop :=
  ∀ t ∈ I, y t ∈ U ∧ ∀ j,
    HasDerivWithinAt (fun s => y s (.inl j)) (fderiv ℝ H (y t) (Pi.single (.inr j) 1)) I t ∧
    HasDerivWithinAt (fun s => y s (.inr j)) (-fderiv ℝ H (y t) (Pi.single (.inl j) 1)) I t

/-- `f` is constant along all solutions for `H`, on intervals of any kind. -/
def Conserved (H : (Ix n → ℝ) → ℝ) (U : Set (Ix n → ℝ)) (f : (Ix n → ℝ) → ℝ) : Prop :=
  ∀ (I : Set ℝ) (y : ℝ → Ix n → ℝ), I.OrdConnected → Solves H U I y →
    ∀ s ∈ I, ∀ t ∈ I, f (y s) = f (y t)

variable {f g h H : (Ix n → ℝ) → ℝ} {U : Set (Ix n → ℝ)} {x : Ix n → ℝ} {I : Set ℝ}
  {y : ℝ → Ix n → ℝ}

lemma solves_iff : Solves H U I y ↔
    ∀ t ∈ I, y t ∈ U ∧ HasDerivWithinAt y (field H (y t)) I t := by
  refine forall₂_congr fun t _ => and_congr_right fun _ => ?_
  rw [hasDerivWithinAt_pi, Sum.forall, ← forall_and]
  exact forall_congr' fun j => by rw [(field_eq H (y t) j).1, (field_eq H (y t) j).2]

/-- `D_f(h) = {f, h}` is a first derivative of `h` in a direction that depends on `f`; here with
the roles exchanged, `{h, f} = Dh(J∇f)`. -/
lemma fderiv_field_eq (h f : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) :
    fderiv ℝ h x (field f x) = bracket h f x := by
  have e : field f x = ∑ i, field f x i • (Pi.single i 1 : Ix n → ℝ) := by
    simpa using pi_eq_sum_univ' (field f x)
  rw [e, map_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib, bracket]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, (field_eq f x j).1, (field_eq f x j).2]
  simp only [smul_eq_mul]
  ring

lemma bracket_swap (f g : (Ix n → ℝ) → ℝ) (x : Ix n → ℝ) : bracket f g x = -bracket g f x := by
  rw [bracket, bracket, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Step 1 -/

/-- The chain rule: `d/dt f = {f, H}`. -/
lemma rate (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) (hy : Solves H U I y) {t : ℝ}
    (ht : t ∈ I) : HasDerivWithinAt (fun s => f (y s)) (bracket f H (y t)) I t := by
  obtain ⟨mem, d⟩ := solves_iff.mp hy t ht
  rw [← fderiv_field_eq]
  exact (hf.differentiableAt (hU.mem_nhds mem)).hasFDerivAt.comp_hasDerivWithinAt t d

lemma conserved_iff (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (hf : DifferentiableOn ℝ f U) :
    Conserved H U f ↔ ∀ x ∈ U, bracket f H x = 0 := by
  constructor
  · intro con x hx
    -- through `x` there is a solution
    obtain ⟨ε, hε, y, rfl, hy⟩ := exists_local hU (field_contDiffOn hU hH) hx
    have h0 : (0 : ℝ) ∈ Icc 0 ε := ⟨le_rfl, hε.le⟩
    have sol : Solves H U (Icc 0 ε) y := solves_iff.mpr hy
    have d := rate hU hf sol h0
    have c : HasDerivWithinAt (fun s => f (y s)) 0 (Icc 0 ε) 0 :=
      (hasDerivWithinAt_const 0 _ (f (y 0))).congr
        (fun s hs => con _ y ordConnected_Icc sol s hs 0 h0) rfl
    exact (uniqueDiffOn_Icc hε 0 h0).eq_deriv _ d c
  · intro zero I y hI hy
    refine constant hI fun t ht => ?_
    have := rate hU hf hy ht
    rwa [zero _ (hy t ht).1] at this

/-! ### Step 2 -/

/-- The second derivative of `h` in the directions `u` and `v`. -/
noncomputable def second (h : (Ix n → ℝ) → ℝ) (x u v : Ix n → ℝ) : ℝ :=
  fderiv ℝ (fderiv ℝ h) x u v

lemma second_symm (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U) (hx : x ∈ U) (u v : Ix n → ℝ) :
    second h x u v = second h x v u :=
  ((hh.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq _ _

/-- The terms of `{f, {g, h}}`: each contains a second derivative of `g` or of `h`. The terms with
second derivatives of `h` are `∑ a_i b_k ∂_i ∂_k h`, where `a = -J∇f` and `b = -J∇g`. -/
lemma nested (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (hh : ContDiffOn ℝ 2 h U) (hx : x ∈ U) :
    bracket f (bracket g h) x =
      second h x (field f x) (field g x) - second g x (field f x) (field h x) := by
  have d : ∀ {φ : (Ix n → ℝ) → ℝ}, ContDiffOn ℝ 2 φ U → ∀ i : Ix n,
      HasFDerivAt (fun z => fderiv ℝ φ z (Pi.single i 1))
        ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single i 1)) x := by
    intro φ hφ i
    have d1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      ((hφ.fderiv_of_isOpen hU (m := 1) (by norm_num)).differentiableOn
        one_ne_zero).differentiableAt (hU.mem_nhds hx)
    refine (d1.hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single i 1) x)).congr_fderiv ?_
    ext v
    simp
  have expand : ∀ (φ ψ : (Ix n → ℝ) → ℝ) (u : Ix n → ℝ), second φ x u (field ψ x) =
      ∑ j, (fderiv ℝ ψ x (Pi.single (.inr j) 1) * second φ x u (Pi.single (.inl j) 1) -
        fderiv ℝ ψ x (Pi.single (.inl j) 1) * second φ x u (Pi.single (.inr j) 1)) := by
    intro φ ψ u
    have e : field ψ x = ∑ i, field ψ x i • (Pi.single i 1 : Ix n → ℝ) := by
      simpa using pi_eq_sum_univ' (field ψ x)
    rw [e, second, map_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, (field_eq ψ x j).1, (field_eq ψ x j).2]
    simp only [smul_eq_mul, second]
    ring
  have D := HasFDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    ((d hg (.inl j)).mul (d hh (.inr j))).sub ((d hg (.inr j)).mul (d hh (.inl j)))
  have D' : HasFDerivAt (bracket g h) _ x := D
  rw [bracket_swap, ← fderiv_field_eq, D'.fderiv, expand, expand, _root_.sum_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [second]
  ring

/-- Part (b): the terms with second derivatives of each function cancel. -/
lemma jacobi (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (hh : ContDiffOn ℝ 2 h U) (hx : x ∈ U) :
    bracket f (bracket g h) x + bracket g (bracket h f) x + bracket h (bracket f g) x = 0 := by
  rw [nested hU hg hh hx, nested hU hh hf hx, nested hU hf hg hx,
    second_symm hU hh hx (field g x), second_symm hU hf hx (field h x),
    second_symm hU hg hx (field h x)]
  ring

/-! ### Step 3 -/

lemma bracket_zero (hU : IsOpen U) (zero : ∀ x ∈ U, g x = 0) (hx : x ∈ U) :
    bracket f g x = 0 := by
  have : g =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hx] with z hz using zero z hz
  simp [bracket, this.fderiv_eq]

lemma bracket_contDiffOn (hU : IsOpen U) (hf : ContDiffOn ℝ 3 f U) (hg : ContDiffOn ℝ 3 g U) :
    ContDiffOn ℝ 2 (bracket f g) U := by
  have d : ∀ {φ : (Ix n → ℝ) → ℝ}, ContDiffOn ℝ 3 φ U → ∀ i : Ix n,
      ContDiffOn ℝ 2 (fun z => fderiv ℝ φ z (Pi.single i 1)) U := fun hφ i =>
    (hφ.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  exact ContDiffOn.sum fun j _ => ((d hf _).mul (d hg _)).sub ((d hf _).mul (d hg _))

/-- Part (c). -/
lemma bracket_conserved (hU : IsOpen U) (hH : ContDiffOn ℝ 2 H U) (hf : ContDiffOn ℝ 3 f U)
    (hg : ContDiffOn ℝ 3 g U) (cf : Conserved H U f) (cg : Conserved H U g) :
    Conserved H U (bracket f g) := by
  have hf2 := hf.of_le (m := 2) (by norm_num)
  have hg2 := hg.of_le (m := 2) (by norm_num)
  have hk := bracket_contDiffOn hU hf hg
  rw [conserved_iff hU hH (hk.differentiableOn two_ne_zero)]
  have zf := (conserved_iff hU hH (hf2.differentiableOn two_ne_zero)).mp cf
  have zg := (conserved_iff hU hH (hg2.differentiableOn two_ne_zero)).mp cg
  intro x hx
  -- `{H, k} = -{f, {g, H}} - {g, {H, f}} = 0`
  have j := jacobi hU hf2 hg2 hH hx
  rw [bracket_zero hU zg hx,
    bracket_zero hU (fun z hz => by rw [bracket_swap, zf z hz, neg_zero]) hx] at j
  rw [bracket_swap]
  linarith

/-- geo.mechanics.poisson.proof, parts (a), (b) and (c). -/
theorem poisson (hU : IsOpen U) :
    (∀ H f : (Ix n → ℝ) → ℝ, ContDiffOn ℝ 2 H U → ContDiffOn ℝ 2 f U →
      (∀ (I : Set ℝ) (y : ℝ → Ix n → ℝ), Solves H U I y → ∀ t ∈ I,
        HasDerivWithinAt (fun s => f (y s)) (bracket f H (y t)) I t) ∧
      (Conserved H U f ↔ ∀ x ∈ U, bracket f H x = 0)) ∧
    (∀ f g h : (Ix n → ℝ) → ℝ, ContDiffOn ℝ 2 f U → ContDiffOn ℝ 2 g U → ContDiffOn ℝ 2 h U →
      ∀ x ∈ U, bracket f (bracket g h) x + bracket g (bracket h f) x +
        bracket h (bracket f g) x = 0) ∧
    ∀ H f g : (Ix n → ℝ) → ℝ, ContDiffOn ℝ 2 H U → ContDiffOn ℝ 3 f U → ContDiffOn ℝ 3 g U →
      Conserved H U f → Conserved H U g → Conserved H U (bracket f g) :=
  ⟨fun _ _ hH hf => ⟨fun _ _ hy _ ht => rate hU (hf.differentiableOn two_ne_zero) hy ht,
    conserved_iff hU hH (hf.differentiableOn two_ne_zero)⟩,
    fun _ _ _ hf hg hh _ hx => jacobi hU hf hg hh hx,
    fun _ _ _ hH hf hg cf cg => bracket_conserved hU hH hf hg cf cg⟩

end Arche.Lessons.Mechanics.Poisson
