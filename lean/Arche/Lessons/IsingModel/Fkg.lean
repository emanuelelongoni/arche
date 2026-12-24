import Arche.Lessons.IsingModel.Model
import Arche.Lessons.IsingModel.FourFunctions

/-!
# The inequality of Fortuin, Kasteleyn and Ginibre

A configuration is the set of its plus spins. The inequality for four functions is applied to
`f μ`, `g μ`, `f g μ` and `μ`. The weights of an Ising model with nonnegative couplings satisfy
the lattice condition, and a change of the fields is an increasing factor of the weight.
-/

noncomputable section
namespace Arche.Lessons.IsingModel.Fkg

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A configuration is the same as the set of the points with the spin 1. -/
def plusOn : Finset V ≃ (V → Bool) where
  toFun S x := decide (x ∈ S)
  invFun σ := univ.filter fun x => σ x = true
  left_inv S := by ext; simp
  right_inv σ := by ext; simp

lemma plusOn_union (S T : Finset V) : plusOn (S ∪ T) = plusOn S ⊔ plusOn T := by
  ext x; simp [plusOn]

lemma plusOn_inter (S T : Finset V) : plusOn (S ∩ T) = plusOn S ⊓ plusOn T := by
  ext x; simp [plusOn]

/-- Step 1 for functions without negative values. -/
lemma nonneg_case {μ f g : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ)
    (lat : ∀ σ τ, μ σ * μ τ ≤ μ (σ ⊔ τ) * μ (σ ⊓ τ)) (hf : Monotone f) (hg : Monotone g)
    (f0 : ∀ σ, 0 ≤ f σ) (g0 : ∀ σ, 0 ≤ g σ) :
    (∑ σ, f σ * μ σ) * (∑ σ, g σ * μ σ) ≤ (∑ σ, f σ * g σ * μ σ) * ∑ σ, μ σ := by
  have four := FourFunctions.four_functions (univ : Finset V)
    (fun S => f (plusOn S) * μ (plusOn S)) (fun S => g (plusOn S) * μ (plusOn S))
    (fun S => f (plusOn S) * g (plusOn S) * μ (plusOn S)) (fun S => μ (plusOn S))
    (fun S _ => mul_nonneg (f0 _) (hμ _)) (fun S _ => mul_nonneg (g0 _) (hμ _))
    (fun S _ => mul_nonneg (mul_nonneg (f0 _) (g0 _)) (hμ _)) (fun S _ => hμ _) ?_
  · simpa only [powerset_univ, Equiv.sum_comp plusOn (fun σ => f σ * μ σ),
      Equiv.sum_comp plusOn (fun σ => g σ * μ σ), Equiv.sum_comp plusOn (fun σ => f σ * g σ * μ σ),
      Equiv.sum_comp plusOn μ] using four
  · intro S _ T _
    rw [plusOn_union, plusOn_inter]
    generalize plusOn S = σ
    generalize plusOn T = τ
    calc f σ * μ σ * (g τ * μ τ) = f σ * g τ * (μ σ * μ τ) := by ring
      _ ≤ f (σ ⊔ τ) * g (σ ⊔ τ) * (μ (σ ⊔ τ) * μ (σ ⊓ τ)) :=
        mul_le_mul (mul_le_mul (hf le_sup_left) (hg le_sup_right) (g0 _) (f0 _)) (lat σ τ)
          (mul_nonneg (hμ _) (hμ _)) (mul_nonneg (f0 _) (g0 _))
      _ = f (σ ⊔ τ) * g (σ ⊔ τ) * μ (σ ⊔ τ) * μ (σ ⊓ τ) := by ring

/-- Step 1: part (a) for all increasing functions. -/
theorem lattice {μ f g : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ)
    (lat : ∀ σ τ, μ σ * μ τ ≤ μ (σ ⊔ τ) * μ (σ ⊓ τ)) (hf : Monotone f) (hg : Monotone g) :
    (∑ σ, f σ * μ σ) * (∑ σ, g σ * μ σ) ≤ (∑ σ, f σ * g σ * μ σ) * ∑ σ, μ σ := by
  -- constants are added; the smallest values are those at the configuration of minus spins
  have low : ∀ σ : V → Bool, ⊥ ≤ σ := fun σ => bot_le
  have key := nonneg_case (f := fun σ => f σ + -f ⊥) (g := fun σ => g σ + -g ⊥) hμ lat
    (fun σ τ h => by simpa using hf h) (fun σ τ h => by simpa using hg h)
    (fun σ => by linarith [hf (low σ)]) (fun σ => by linarith [hg (low σ)])
  generalize -f ⊥ = c at key
  generalize -g ⊥ = d at key
  have e1 : ∑ σ, (f σ + c) * μ σ = ∑ σ, f σ * μ σ + c * ∑ σ, μ σ := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have e2 : ∑ σ, (g σ + d) * μ σ = ∑ σ, g σ * μ σ + d * ∑ σ, μ σ := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  have e3 : ∑ σ, (f σ + c) * (g σ + d) * μ σ = ∑ σ, f σ * g σ * μ σ + d * ∑ σ, f σ * μ σ +
      c * ∑ σ, g σ * μ σ + c * d * ∑ σ, μ σ := by
    simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2, e3] at key
  -- both sides have changed by the same number
  linear_combination key

/-! ### Step 2: the weights of the Ising model -/

/-- The larger and the smaller spin have the same sum as the two spins. -/
lemma sup_add_inf (a b : Bool) : sp (a ⊔ b) + sp (a ⊓ b) = sp a + sp b := by
  cases a <;> cases b <;> simp

lemma sp_mono {a b : Bool} (h : a ≤ b) : sp a ≤ sp b := by
  cases a <;> cases b <;> first | exact absurd h (by decide) | norm_num

/-- The inequality for a pair of points. -/
lemma pair_ineq (a b a' b' : Bool) :
    sp a * sp b + sp a' * sp b' ≤
      sp (a ⊔ a') * sp (b ⊔ b') + sp (a ⊓ a') * sp (b ⊓ b') := by
  -- the case in which the two points are ordered in opposite ways
  have opposite : ∀ a b a' b' : Bool, a' ≤ a → b ≤ b' →
      sp a * sp b + sp a' * sp b' ≤
        sp (a ⊔ a') * sp (b ⊔ b') + sp (a ⊓ a') * sp (b ⊓ b') := by
    intro a b a' b' h h'
    rw [sup_eq_left.2 h, sup_eq_right.2 h', inf_eq_right.2 h, inf_eq_left.2 h']
    linarith [mul_nonneg (sub_nonneg.2 (sp_mono h)) (sub_nonneg.2 (sp_mono h'))]
  rcases le_total a a' with h | h <;> rcases le_total b b' with h' | h'
  · rw [sup_eq_right.2 h, sup_eq_right.2 h', inf_eq_left.2 h, inf_eq_left.2 h', add_comm]
  · have := opposite a' b' a b h h'
    rwa [sup_comm a' a, sup_comm b' b, inf_comm a' a, inf_comm b' b, add_comm] at this
  · exact opposite a b a' b' h h'
  · rw [sup_eq_left.2 h, sup_eq_left.2 h', inf_eq_right.2 h, inf_eq_right.2 h']

/-- Step 2: the lattice condition. -/
theorem ising_lattice {K : V → V → ℝ} (pos : ∀ x y, x ≠ y → 0 ≤ K x y) (h : V → ℝ)
    (σ τ : V → Bool) :
    weight (ising K h) σ * weight (ising K h) τ ≤
      weight (ising K h) (σ ⊔ τ) * weight (ising K h) (σ ⊓ τ) := by
  simp only [weight_ising, ← Real.exp_add]
  apply Real.exp_le_exp.2
  have fields : ∑ x, h x * sp ((σ ⊔ τ) x) + ∑ x, h x * sp ((σ ⊓ τ) x) =
      ∑ x, h x * sp (σ x) + ∑ x, h x * sp (τ x) := by
    simp only [← sum_add_distrib, ← mul_add, Pi.sup_apply, Pi.inf_apply, sup_add_inf]
  have couplings : ∑ x, ∑ y ∈ univ.erase x, K x y * sp (σ x) * sp (σ y) +
      ∑ x, ∑ y ∈ univ.erase x, K x y * sp (τ x) * sp (τ y) ≤
      ∑ x, ∑ y ∈ univ.erase x, K x y * sp ((σ ⊔ τ) x) * sp ((σ ⊔ τ) y) +
      ∑ x, ∑ y ∈ univ.erase x, K x y * sp ((σ ⊓ τ) x) * sp ((σ ⊓ τ) y) := by
    simp only [← sum_add_distrib, mul_assoc, ← mul_add]
    exact sum_le_sum fun x _ => sum_le_sum fun y hy =>
      mul_le_mul_of_nonneg_left (pair_ineq _ _ _ _) (pos x y (ne_of_mem_erase hy).symm)
  linarith

/-- Step 2: part (b). -/
theorem correlation {K : V → V → ℝ} (pos : ∀ x y, x ≠ y → 0 ≤ K x y) (h : V → ℝ)
    {f g : (V → Bool) → ℝ} (hf : Monotone f) (hg : Monotone g) :
    avg (ising K h) f * avg (ising K h) g ≤ avg (ising K h) fun σ => f σ * g σ := by
  have hZ := part_pos (ising K h)
  have key := lattice (fun σ => (weight_pos (ising K h) σ).le) (ising_lattice pos h) hf hg
  rw [avg, avg, avg, div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right key hZ.le

/-! ### Step 3: larger fields -/

/-- Step 3: part (c). -/
theorem larger_fields {K : V → V → ℝ} (pos : ∀ x y, x ≠ y → 0 ≤ K x y) {h h' : V → ℝ}
    (hh : ∀ x, h x ≤ h' x) {f : (V → Bool) → ℝ} (hf : Monotone f) :
    avg (ising K h) f ≤ avg (ising K h') f := by
  let g : (V → Bool) → ℝ := fun σ => Real.exp (∑ x, (h' x - h x) * sp (σ x))
  have hg : Monotone g := fun σ τ hστ => Real.exp_le_exp.2 (sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (sp_mono (hστ x)) (sub_nonneg.2 (hh x)))
  -- the new weight is `g w`
  have new : ∀ σ, weight (ising K h') σ = g σ * weight (ising K h) σ := by
    intro σ
    rw [weight_ising, weight_ising, ← Real.exp_add]
    congr 1
    simp only [sub_mul, sum_sub_distrib]
    ring
  have hZ := part_pos (ising K h)
  have gpos : 0 < avg (ising K h) g :=
    div_pos (sum_pos (fun σ _ => mul_pos (Real.exp_pos _) (weight_pos _ σ)) univ_nonempty) hZ
  -- the new average is `⟨f g⟩ / ⟨g⟩`
  have quot : avg (ising K h') f = avg (ising K h) (fun σ => f σ * g σ) / avg (ising K h) g := by
    rw [avg, avg, avg, div_div_div_cancel_right₀ (ne_of_gt hZ)]
    simp only [part, new, mul_assoc]
  rw [quot, le_div_iff₀ gpos]
  exact correlation pos h hf hg

/-- The three parts of the inequality, certifying `prob.ising.fkg.proof`. -/
theorem fkg :
    (∀ μ f g : (V → Bool) → ℝ, (∀ σ, 0 ≤ μ σ) →
      (∀ σ τ, μ σ * μ τ ≤ μ (σ ⊔ τ) * μ (σ ⊓ τ)) → Monotone f → Monotone g →
      (∑ σ, f σ * μ σ) * (∑ σ, g σ * μ σ) ≤ (∑ σ, f σ * g σ * μ σ) * ∑ σ, μ σ) ∧
    (∀ K : V → V → ℝ, (∀ x y, K x y = K y x) → (∀ x y, x ≠ y → 0 ≤ K x y) → ∀ h : V → ℝ,
      (∀ σ τ, weight (ising K h) σ * weight (ising K h) τ ≤
        weight (ising K h) (σ ⊔ τ) * weight (ising K h) (σ ⊓ τ)) ∧
      (∀ f g : (V → Bool) → ℝ, Monotone f → Monotone g →
        avg (ising K h) f * avg (ising K h) g ≤ avg (ising K h) fun σ => f σ * g σ) ∧
      ∀ h' : V → ℝ, (∀ x, h x ≤ h' x) → ∀ f : (V → Bool) → ℝ, Monotone f →
        avg (ising K h) f ≤ avg (ising K h') f) :=
  ⟨fun _ _ _ hμ lat hf hg => lattice hμ lat hf hg, fun _ _ pos h =>
    ⟨ising_lattice pos h, fun _ _ hf hg => correlation pos h hf hg,
      fun _ hh _ hf => larger_fields pos hh hf⟩⟩

end Arche.Lessons.IsingModel.Fkg
