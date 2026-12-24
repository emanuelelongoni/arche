import Arche.Lessons.CombExpanders.Shared

/-! The zig-zag product (comb.expanders.zig-zag). -/

open Finset
namespace Arche.Lessons.CombExpanders.ZigZag
set_option linter.unusedSectionVars false
universe u v w
variable {V : Type u} {I : Type v} {J : Type w}

/-- The zig-zag product: a step in `H`, a step in `G`, and a step in `H`. -/
def zigzag (G : LGraph V I) (H : LGraph I J) : LGraph (V × I) (J × J) where
  rho p :=
    let s1 := H.rho (p.1.2, p.2.1)
    let s2 := G.rho (p.1.1, s1.1)
    let s3 := H.rho (s2.2, p.2.2)
    ((s2.1, s3.1), (s3.2, s1.2))
  -- The three steps are undone in the opposite order.
  inv p := by simp [H.inv, G.inv]

variable [Fintype V] [Fintype I] [Fintype J] (G : LGraph V I) (H : LGraph I J)

/-- The small graph acts on each cloud. -/
noncomputable def B : (V × I → ℝ) →ₗ[ℝ] (V × I → ℝ) where
  toFun f p := H.M (fun i => f (p.1, i)) p.2
  map_add' f g := by ext p; exact congrFun (H.M.map_add (fun i => f (p.1, i)) _) p.2
  map_smul' c f := by ext p; exact congrFun (H.M.map_smul c fun i => f (p.1, i)) p.2

/-- The large graph permutes all points. -/
def P : (V × I → ℝ) →ₗ[ℝ] (V × I → ℝ) where
  toFun f p := f (G.rho p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma dot_prod (f g : V × I → ℝ) :
    dot f g = ∑ v, dot (fun i => f (v, i)) fun i => g (v, i) := Fintype.sum_prod_type _

/-- Step 1: the operator of the product is `B P B`. -/
lemma operator (f : V × I → ℝ) : (zigzag G H).M f = B H (P G (B H f)) := by
  ext p
  simp only [LGraph.M, zigzag, B, P, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_prod,
    Fintype.sum_prod_type, ← mul_sum]
  push_cast
  rw [mul_inv, mul_assoc]

lemma B_symm (f g : V × I → ℝ) : dot (B H f) g = dot f (B H g) := by
  rw [dot_prod, dot_prod]
  exact sum_congr rfl fun v _ => M_symm H (fun i => f (v, i)) fun i => g (v, i)

lemma P_symm (f g : V × I → ℝ) : dot (P G f) g = dot f (P G g) := by
  refine Fintype.sum_equiv ⟨G.rho, G.rho, G.inv, G.inv⟩ _ _ fun p => ?_
  simp [P, G.inv]

lemma P_nrm (f : V × I → ℝ) : nrm (P G f) = nrm f := by
  rw [nrm, nrm, P_symm]
  congr 2
  ext p; simp [P, G.inv]

/-- The mean of `f` over the cloud of `v`. -/
noncomputable def mean (f : V × I → ℝ) (v : V) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, f (v, i)

/-- The part of `f` that is constant on the clouds. -/
noncomputable def flat (f : V × I → ℝ) : V × I → ℝ := fun p => mean f p.1

section step2
variable [Nonempty I] (f : V × I → ℝ)

/-- On each cloud `h = f - g` has the sum `0`. -/
lemma rest_sum (v : V) : ∑ i, (f - flat f) (v, i) = 0 := by
  have : (Fintype.card I : ℝ) ≠ 0 := by simp
  simp [flat, mean, sum_sub_distrib, this]

lemma orth : dot (flat f) (f - flat f) = 0 := by
  rw [dot_prod]
  refine sum_eq_zero fun v _ => ?_
  have : dot (fun i => flat f (v, i)) (fun i => (f - flat f) (v, i)) =
    mean f v * ∑ i, (f - flat f) (v, i) := by rw [mul_sum]; rfl
  rw [this, rest_sum, mul_zero]

lemma pythagoras : dot f f = dot (flat f) (flat f) + dot (f - flat f) (f - flat f) := by
  have h := orth f
  have e : f = flat f + (f - flat f) := by simp
  calc dot f f = dot (flat f + (f - flat f)) (flat f + (f - flat f)) := by rw [← e]
    _ = _ := by
      rw [dot_add_left, dot_add_right, dot_add_right, dot_comm (f - flat f) (flat f), h]; ring

variable [Nonempty J]

lemma B_flat : B H (flat f) = flat f := by
  ext p; exact congrFun (M_const H (mean f p.1)) p.2

lemma B_rest : nrm (B H (f - flat f)) ≤ H.lam * nrm (f - flat f) := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (lam_nonneg H) (nrm_nonneg _)) |>.2
  rw [mul_pow, nrm_sq, nrm_sq, dot_prod, dot_prod, mul_sum]
  refine sum_le_sum fun v _ => ?_
  have := pow_le_pow_left₀ (nrm_nonneg _) (nrm_M_le_lam H (rest_sum f v)) 2
  rwa [mul_pow, nrm_sq, nrm_sq] at this

omit [Nonempty J] in
/-- `⟨P g, g⟩ = D⟨M_G f̄, f̄⟩` and `|g|² = D|f̄|²`. -/
lemma flat_form (hf : ∑ p, f p = 0) :
    |dot (P G (flat f)) (flat f)| ≤ G.lam * dot (flat f) (flat f) := by
  have hD : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have h0 : ∑ v, mean f v = 0 := by
    simp only [mean, ← mul_sum]; rw [← Fintype.sum_prod_type, hf, mul_zero]
  have h1 : dot (P G (flat f)) (flat f) = Fintype.card I * dot (G.M (mean f)) (mean f) := by
    rw [dot_prod]
    simp only [dot, P, flat, LGraph.M, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_mul, ← mul_sum]; field_simp
  have h2 : dot (flat f) (flat f) = Fintype.card I * dot (mean f) (mean f) := by
    rw [dot_prod]; simp [dot, flat, mul_sum]
  rw [h1, h2, abs_mul, abs_of_pos hD, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (abs_dot_M_le G h0) hD.le

end step2

/-- Step 3. -/
lemma bound [Nonempty I] [Nonempty J] (f : V × I → ℝ) (hf : ∑ p, f p = 0) :
    |dot ((zigzag G H).M f) f| ≤ (G.lam + H.lam + H.lam ^ 2) * dot f f := by
  set g := flat f with hg
  set h := f - flat f with hh
  have split : B H f = g + B H h := by
    calc B H f = B H (flat f + (f - flat f)) := by rw [add_sub_cancel]
      _ = _ := by rw [map_add, B_flat]
  have form : dot ((zigzag G H).M f) f =
      dot (P G g) g + 2 * dot (P G g) (B H h) + dot (P G (B H h)) (B H h) := by
    rw [operator, B_symm, split, map_add, dot_add_left, dot_add_right, dot_add_right,
      P_symm G (B H h) g, dot_comm (B H h) (P G g)]
    ring
  have a := flat_form G f hf
  have Bh := B_rest H f
  have b : |dot (P G g) (B H h)| ≤ H.lam * (nrm g * nrm h) := by
    refine (abs_dot_le _ _).trans ?_
    rw [P_nrm]
    calc _ ≤ nrm g * (H.lam * nrm h) := mul_le_mul_of_nonneg_left Bh (nrm_nonneg g)
      _ = _ := by ring
  have c : |dot (P G (B H h)) (B H h)| ≤ H.lam ^ 2 * dot h h := by
    refine (abs_dot_le _ _).trans ?_
    rw [P_nrm, ← nrm_sq h, ← mul_pow, ← sq]
    exact pow_le_pow_left₀ (nrm_nonneg _) Bh 2
  have am : 2 * (nrm g * nrm h) ≤ dot g g + dot h h := by
    rw [← nrm_sq, ← nrm_sq]; nlinarith [sq_nonneg (nrm g - nrm h)]
  have py : dot f f = dot g g + dot h h := pythagoras f
  rw [form]
  have t := abs_add_three (dot (P G g) g) (2 * dot (P G g) (B H h)) (dot (P G (B H h)) (B H h))
  rw [abs_mul, abs_two] at t
  have l1 := lam_nonneg G
  have l2 := lam_nonneg H
  have am' := mul_le_mul_of_nonneg_left am l2
  have g0 := mul_nonneg (add_nonneg l1 (sq_nonneg H.lam)) (add_nonneg (dot_self_nonneg g)
    (dot_self_nonneg h))
  rw [py]
  nlinarith [mul_nonneg l1 (dot_self_nonneg h), mul_nonneg (sq_nonneg H.lam) (dot_self_nonneg g)]

/-- comb.expanders.zig-zag.proof -/
theorem zig_zag [Nontrivial V] [Nontrivial I] [Nonempty J] :
    (∀ v i a b i' a' w j' j b', H.rho (i, a) = (i', a') → G.rho (v, i') = (w, j') →
      H.rho (j', b) = (j, b') → (zigzag G H).rho ((v, i), (a, b)) = ((w, j), (b', a'))) ∧
    (∀ p, (zigzag G H).rho ((zigzag G H).rho p) = p) ∧
    Fintype.card (J × J) = Fintype.card J ^ 2 ∧
    Fintype.card (V × I) = Fintype.card V * Fintype.card I ∧
    (zigzag G H).lam ≤ G.lam + H.lam + H.lam ^ 2 := by
  refine ⟨?_, (zigzag G H).inv, by rw [Fintype.card_prod, sq], Fintype.card_prod _ _,
    lam_le_of_form _ (bound G H)⟩
  intro v i a b i' a' w j' j b' h1 h2 h3
  simp [zigzag, h1, h2, h3]

end Arche.Lessons.CombExpanders.ZigZag
