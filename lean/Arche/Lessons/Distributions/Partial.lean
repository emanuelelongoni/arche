import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
open Set Filter
open scoped Topology ContDiff
namespace Arche.Lessons.Distributions.Partial

/-!
# Partial derivatives `∂^α` and the norms `‖φ‖_N`

The family on distributions uses `ℝⁿ` and `ℝ`. Both are spaces with a fixed basis of directions
`e₁, …, eₙ`, along which the partial derivatives are taken.
-/

/-- A real normed space with a chosen basis of `n` directions. -/
class Coord (n : outParam ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  basis : Module.Basis (Fin n) ℝ E

/-- `ℝⁿ` with the standard basis. -/
noncomputable instance euclidean (n : ℕ) : Coord n (EuclideanSpace ℝ (Fin n)) :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis⟩

/-- `ℝ` with the direction `1`. -/
noncomputable instance line : Coord 1 ℝ := ⟨Module.Basis.singleton (Fin 1) ℝ⟩

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E]

/-- The direction `e_i`. -/
noncomputable def e (i : Fin n) : E := Coord.basis i

/-- The coordinate `x_i`, as a linear function. -/
noncomputable def coord (i : Fin n) : E →ₗ[ℝ] ℝ := Coord.basis.coord i

lemma e_line (i : Fin 1) : (e i : ℝ) = 1 := by simp [e, Coord.basis]

lemma coord_line (i : Fin 1) (x : ℝ) : coord i x = x := by
  simp [coord, Coord.basis]

lemma coord_e (i j : Fin n) : coord i (e j : E) = if i = j then 1 else 0 := by
  simp [coord, e, Finsupp.single_apply]

lemma sum_coord (x : E) : ∑ i, coord i x • (e i : E) = x := by
  simp [coord, e]

/-- The partial derivative `∂_i f`. -/
noncomputable def pd (i : Fin n) (f : E → ℂ) : E → ℂ := fun x => fderiv ℝ f x (e i)

/-- The derivatives in the directions of a word, `∂_{i₁} ⋯ ∂_{i_k} f`. -/
noncomputable def W (w : List (Fin n)) (f : E → ℂ) : E → ℂ := w.foldr pd f

/-- The word `1⋯1 2⋯2 ⋯ n⋯n` with `α_i` letters `i`. -/
def word (α : Fin n → ℕ) : List (Fin n) := (List.finRange n).flatMap fun i => List.replicate (α i) i

/-- `∂^α f = ∂₁^{α₁} ⋯ ∂ₙ^{αₙ} f`. -/
noncomputable def D (α : Fin n → ℕ) (f : E → ℂ) : E → ℂ := W (word α) f

/-- `|α| = α₁ + ⋯ + αₙ`. -/
def order (α : Fin n → ℕ) : ℕ := ∑ i, α i

lemma pd_line (i : Fin 1) (f : ℝ → ℂ) : pd i f = deriv f := by
  ext x; simp [pd, e_line]

lemma count_word (α : Fin n → ℕ) (i : Fin n) : (word α).count i = α i := by
  rw [word, List.count_flatMap]
  have : (List.count i ∘ fun j => List.replicate (α j) j) = fun j => if j = i then α j else 0 := by
    ext j; simp [List.count_replicate]
  rw [this, ← List.ofFn_eq_map, List.sum_ofFn]
  simp

lemma sum_count (w : List (Fin n)) : ∑ i, w.count i = w.length := by
  induction w with
  | nil => simp
  | cons a w ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

lemma length_word (α : Fin n → ℕ) : (word α).length = order α := by
  rw [← sum_count, order]; simp [count_word]

lemma word_perm {α : Fin n → ℕ} {w : List (Fin n)} (h : ∀ i, w.count i = α i) :
    (word α).Perm w := by
  rw [List.perm_iff_count]; intro i; rw [count_word, h]

@[simp] lemma W_nil (f : E → ℂ) : W [] f = f := rfl
@[simp] lemma W_cons (i : Fin n) (w) (f : E → ℂ) : W (i :: w) f = pd i (W w f) := rfl
lemma W_append (v w : List (Fin n)) (f : E → ℂ) : W (v ++ w) f = W v (W w f) := by
  simp [W]

/-- For a differentiable function `∂_i f(x)` is the derivative of `t ↦ f(x + t e_i)` at `0`. -/
lemma pd_eq_deriv {f : E → ℂ} {x : E} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    pd i f x = deriv (fun t : ℝ => f (x + t • e i)) 0 := hf.lineDeriv_eq_fderiv.symm

/-- On `ℝ` the partial derivatives are the usual derivatives `f^{(k)}`. -/
lemma D_line (α : Fin 1 → ℕ) (f : ℝ → ℂ) : D α f = iteratedDeriv (α 0) f := by
  have h (k : ℕ) : W (List.replicate k 0) f = iteratedDeriv k f := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, W_cons, ih, pd_line, iteratedDeriv_succ]
  rw [D, ← h]; simp [word, List.finRange_succ]

@[simp] lemma word_zero : word (0 : Fin n → ℕ) = [] := by simp [word]
@[simp] lemma D_zero (f : E → ℂ) : D 0 f = f := by simp [D]
@[simp] lemma order_zero : order (0 : Fin n → ℕ) = 0 := by simp [order]
lemma order_add_single (α : Fin n → ℕ) (i) : order (α + Pi.single i 1) = order α + 1 := by
  simp [order, Finset.sum_add_distrib]

lemma exists_pred {α : Fin n → ℕ} {k : ℕ} (h : order α = k + 1) :
    ∃ i β, α = β + Pi.single i 1 ∧ order β = k := by
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, α i ≠ 0 := by
    by_contra! H
    simp [order, Finset.sum_eq_zero H] at h
  have : α = (α - Pi.single i 1) + Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [Pi.single_eq_of_ne hj]
  refine ⟨i, _, this, ?_⟩
  rw [this, order_add_single] at h
  omega

section on
variable {U : Set E} {f g : E → ℂ}

lemma pd_smoothOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i : Fin n) :
    ContDiffOn ℝ ∞ (pd i f) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

lemma W_smoothOn (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (w : List (Fin n)) :
    ContDiffOn ℝ ∞ (W w f) U := by
  induction w with
  | nil => exact hf
  | cons i w ih => exact pd_smoothOn hU ih i

lemma pd_congr (hU : IsOpen U) (h : EqOn f g U) (i : Fin n) : EqOn (pd i f) (pd i g) U :=
  fun x hx => by simp [pd, (h.eventuallyEq_of_mem (hU.mem_nhds hx)).fderiv_eq]

lemma W_congr (hU : IsOpen U) (h : EqOn f g U) (w : List (Fin n)) : EqOn (W w f) (W w g) U := by
  induction w with
  | nil => exact h
  | cons i w ih => exact pd_congr hU ih i

lemma diffAt (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x} (hx : x ∈ U) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)

/-- The order of two derivatives can be exchanged. -/
lemma pd_comm (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (i j : Fin n) :
    EqOn (pd i (pd j f)) (pd j (pd i f)) U := by
  intro x hx
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  have key (a b : Fin n) : pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    unfold pd
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact ((hf.contDiffAt (hU.mem_nhds hx)).isSymmSndFDerivAt (by simp)).eq _ _

lemma W_perm (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {v w : List (Fin n)} (h : v.Perm w) :
    EqOn (W v f) (W w f) U := by
  induction h with
  | nil => exact fun _ _ => rfl
  | cons i _ ih => exact pd_congr hU ih i
  | swap i j l => exact pd_comm hU (W_smoothOn hU hf l) j i
  | trans _ _ h1 h2 => exact h1.trans h2

lemma D_eq_W (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {α : Fin n → ℕ} {w : List (Fin n)}
    (h : ∀ i, w.count i = α i) : EqOn (D α f) (W w f) U := W_perm hU hf (word_perm h)

lemma D_add_single (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (α : Fin n → ℕ) (i : Fin n) :
    EqOn (D (α + Pi.single i 1) f) (pd i (D α f)) U :=
  D_eq_W hU hf (w := i :: word α) fun j => by
    by_cases h : i = j
    · subst h; simp [count_word]
    · simp [count_word, h]

lemma D_add_single' (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (α : Fin n → ℕ) (i : Fin n) :
    EqOn (D (α + Pi.single i 1) f) (D α (pd i f)) U := by
  have := D_eq_W hU hf (α := α + Pi.single i 1) (w := word α ++ [i]) fun j => by
    by_cases h : i = j
    · subst h; simp [count_word]
    · simp [count_word, h]
  rwa [W_append] at this

lemma pd_add (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (i : Fin n) :
    EqOn (pd i (f + g)) (pd i f + pd i g) U := fun x hx => by
  simp [pd, fderiv_add (diffAt hU hf hx) (diffAt hU hg hx)]

lemma W_add (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (w : List (Fin n)) : EqOn (W w (f + g)) (W w f + W w g) U := by
  induction w with
  | nil => exact fun _ _ => rfl
  | cons i w ih =>
    exact (pd_congr hU ih i).trans (pd_add hU (W_smoothOn hU hf w) (W_smoothOn hU hg w) i)

omit [Coord n E] in
lemma mul_smoothOn (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    ContDiffOn ℝ ∞ (f * g) U := hf.mul hg

lemma pd_mul (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (i : Fin n) :
    EqOn (pd i (f * g)) (pd i f * g + f * pd i g) U := fun x hx => by
  simp [pd, fderiv_mul (diffAt hU hf hx) (diffAt hU hg hx)]; ring

end on

lemma pd_const_smul (c : ℂ) (f : E → ℂ) (i : Fin n) : pd i (c • f) = c • pd i f := by
  ext x; simp [pd, fderiv_const_smul_field]

lemma W_const_smul (c : ℂ) (f : E → ℂ) (w : List (Fin n)) : W w (c • f) = c • W w f := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [W_cons, ih, pd_const_smul]; rfl

section all
variable {f g : E → ℂ}

lemma pd_smooth (hf : ContDiff ℝ ∞ f) (i : Fin n) : ContDiff ℝ ∞ (pd i f) :=
  contDiffOn_univ.mp (pd_smoothOn isOpen_univ hf.contDiffOn i)

lemma W_smooth (hf : ContDiff ℝ ∞ f) (w : List (Fin n)) : ContDiff ℝ ∞ (W w f) :=
  contDiffOn_univ.mp (W_smoothOn isOpen_univ hf.contDiffOn w)

lemma D_smooth (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) : ContDiff ℝ ∞ (D α f) := W_smooth hf _

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord n E] in
lemma eq_of_eqOn_univ {f g : E → ℂ} (h : EqOn f g univ) : f = g := funext fun x => h (mem_univ x)

lemma pd_comm' (hf : ContDiff ℝ ∞ f) (i j : Fin n) : pd i (pd j f) = pd j (pd i f) :=
  eq_of_eqOn_univ (pd_comm isOpen_univ hf.contDiffOn i j)

lemma D_succ (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) (i) : D (α + Pi.single i 1) f = pd i (D α f) :=
  eq_of_eqOn_univ (D_add_single isOpen_univ hf.contDiffOn α i)

lemma D_succ' (hf : ContDiff ℝ ∞ f) (α : Fin n → ℕ) (i) : D (α + Pi.single i 1) f = D α (pd i f) :=
  eq_of_eqOn_univ (D_add_single' isOpen_univ hf.contDiffOn α i)

lemma W_add' (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (w : List (Fin n)) :
    W w (f + g) = W w f + W w g :=
  eq_of_eqOn_univ (W_add isOpen_univ hf.contDiffOn hg.contDiffOn w)

lemma pd_add' (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    pd i (f + g) = pd i f + pd i g := W_add' hf hg [i]

lemma pd_mul' (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin n) :
    pd i (f * g) = pd i f * g + f * pd i g :=
  eq_of_eqOn_univ (pd_mul isOpen_univ hf.contDiffOn hg.contDiffOn i)

lemma pd_support (f : E → ℂ) (i : Fin n) : tsupport (pd i f) ⊆ tsupport f := by
  apply closure_minimal _ (isClosed_tsupport f)
  intro x hx
  apply support_fderiv_subset ℝ
  intro h; exact hx (by simp [pd, h])

lemma W_support (f : E → ℂ) (w : List (Fin n)) : tsupport (W w f) ⊆ tsupport f := by
  induction w with
  | nil => rfl
  | cons i w ih => exact (pd_support _ i).trans ih

end all

/-- The estimate in the product rule at one point `x`: if `|∂^β f(x)| ≤ A ε^{M-|β|}` and
`|∂^γ g(x)| ≤ B ε^{-|γ|}`, then `|∂^α(fg)(x)| ≤ 2^{|α|} A B ε^{M-|α|}`. -/
lemma mul_bound {U : Set E} (hU : IsOpen U) {x : E} (hx : x ∈ U) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∀ (f g : E → ℂ) (_ : ContDiffOn ℝ ∞ f U) (_ : ContDiffOn ℝ ∞ g U) (A B : ℝ) (M : ℤ),
      (∀ β : Fin n → ℕ, order β ≤ N → ‖D β f x‖ ≤ A * ε ^ (M - order β)) →
      (∀ γ : Fin n → ℕ, order γ ≤ N → ‖D γ g x‖ ≤ B * ε ^ (-(order γ : ℤ))) →
      ∀ α : Fin n → ℕ, order α ≤ N → ‖D α (f * g) x‖ ≤ 2 ^ order α * A * B * ε ^ (M - order α) := by
  induction N with
  | zero =>
    intro f g hf hg A B M hA hB α hα
    have h0 : α = 0 := by
      ext i; simp only [order, Nat.le_zero, Finset.sum_eq_zero_iff] at hα; exact hα i (Finset.mem_univ i)
    subst h0
    have a := hA 0 (by simp)
    have b := hB 0 (by simp)
    simp only [D_zero, order_zero, Nat.cast_zero, sub_zero, neg_zero, zpow_zero, mul_one,
      pow_zero, one_mul, Pi.mul_apply, norm_mul] at a b ⊢
    calc _ ≤ (A * ε ^ M) * B := mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)
      _ = _ := by ring
  | succ N ih =>
    intro f g hf hg A B M hA hB α hα
    rcases Nat.lt_or_ge (order α) (N + 1) with h | h
    · exact ih f g hf hg A B M (fun β hβ => hA β (by omega)) (fun β hβ => hB β (by omega)) α (by omega)
    obtain ⟨i, β, rfl, hβ⟩ := exists_pred (le_antisymm hα h)
    have e1 : D (β + Pi.single i 1) (f * g) x = D β (pd i f * g) x + D β (f * pd i g) x := by
      rw [D_add_single' hU (mul_smoothOn hf hg) β i hx, D, W_congr hU (pd_mul hU hf hg i) _ hx]
      exact W_add hU (mul_smoothOn (pd_smoothOn hU hf i) hg) (mul_smoothOn hf (pd_smoothOn hU hg i)) _ hx
    have b1 := ih (pd i f) g (pd_smoothOn hU hf i) hg A B (M - 1) (fun γ hγ => by
        rw [← D_add_single' hU hf γ i hx]
        convert hA (γ + Pi.single i 1) (by rw [order_add_single]; omega) using 3
        rw [order_add_single]; push_cast; ring) (fun γ hγ => hB γ (by omega)) β hβ.le
    have b2 := ih f (pd i g) hf (pd_smoothOn hU hg i) A (B * ε⁻¹) M (fun γ hγ => hA γ (by omega))
      (fun γ hγ => by
        rw [← D_add_single' hU hg γ i hx]
        convert hB (γ + Pi.single i 1) (by rw [order_add_single]; omega) using 1
        rw [order_add_single, mul_assoc, ← zpow_neg_one, ← zpow_add₀ hε.ne']; push_cast
        ring_nf) β hβ.le
    rw [e1]
    refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
    have e2 : ε ^ (M - 1 - (order β : ℤ)) = ε⁻¹ * ε ^ (M - (order β : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hε.ne']; ring_nf
    have e3 : ε ^ (M - ((order β + 1 : ℕ) : ℤ)) = ε⁻¹ * ε ^ (M - (order β : ℤ)) := by
      rw [← zpow_neg_one, ← zpow_add₀ hε.ne']; push_cast; ring_nf
    rw [order_add_single, e2, e3, pow_succ]; ring

end Arche.Lessons.Distributions.Partial
