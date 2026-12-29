import Mathlib
import Arche.Lessons.LieGroups.Products


namespace Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Closed

open NormedSpace Filter LieGroups.Products
open scoped Matrix.Norms.Operator Topology
abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

theorem certificate {d : ℕ} (G : Set (M d)) (units : ∀ X ∈ G, IsUnit X)
    (closed : IsClosed ((Subtype.val : {X : M d // IsUnit X} → M d) ⁻¹' G))
    (mul : ∀ {X Y : M d}, X ∈ G → Y ∈ G → X*Y ∈ G)
    (A B : M d) (ha : ∀ r : ℝ, exp (r • A) ∈ G) (hb : ∀ r : ℝ, exp (r • B) ∈ G)
    (t : ℝ) : exp (t • (A+B)) ∈ G ∧ exp (t • (A*B-B*A)) ∈ G := by
  have one : (1 : M d) ∈ G := by simpa using ha 0
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have allmem (X : M 0) : X ∈ G := by rw [Subsingleton.elim X 1]; exact one
    exact ⟨allmem _, allmem _⟩
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have pow {X : M d} (hx : X ∈ G) (n : ℕ) : X^n ∈ G := by
    induction n with
    | zero => simpa
    | succ n ih => rw [pow_succ]; exact mul ih hx
  have lim {X : M d} {f : ℕ → M d} (hf : Tendsto f atTop (𝓝 (exp X)))
      (mem : ∀ n, f n ∈ G) : exp X ∈ G := by
    let g : ℕ → {X : M d // IsUnit X} := fun n => ⟨f n, units _ (mem n)⟩
    have hg : Tendsto g atTop (𝓝 ⟨exp X, Matrix.isUnit_exp X⟩) := tendsto_subtype_rng.mpr hf
    exact closed.mem_of_tendsto hg (Eventually.of_forall mem)
  constructor
  · rw [smul_add]
    apply lim (LieGroups.Products.sum (t • A) (t • B))
    intro n
    simp only [smul_smul]
    exact pow (mul (ha _) (hb _)) _
  · rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    apply lim (commutator (t • A) B)
    intro n
    simp only [smul_neg, smul_smul, ← neg_smul]
    exact pow (mul (mul (mul (ha _) (hb _)) (ha _)) (hb _)) _

end Arche.Lessons.Astra.ClaimsDevAnaStepsTurnsIntoTheGap1.Closed
