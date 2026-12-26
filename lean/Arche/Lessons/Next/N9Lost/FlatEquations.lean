import Arche.Lessons.Next.N9Lost.Vanish
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Flat.Basic

/-!
# Flat means that no solution is an accident

Certificate for `mod.lost.flat-equations.proof`.  The route is that of the prose: tensor the kernel
of the matrix, solve one equation after the other, and go back to flatness with `Vanish.vanish`.
The equational criterion of Mathlib is not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Next.N9Lost.FlatEquations

open TensorProduct Matrix

universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The column `A y` for a matrix `A` over `R` and a column `y` with entries in `M`. -/
def act {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (y : Fin n → M) : Fin m → M :=
  fun j => ∑ i, A j i • y i

theorem act_mul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) R) (S : Matrix (Fin n) (Fin k) R)
    (w : Fin k → M) : act (A * S) w = act A (act S w) := by
  funext j
  simp only [act, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm

/-- `y = s₁ z₁ + … + s_q z_q` with solutions `s_l ∈ Rⁿ` of `A s = 0` and elements `z_l ∈ M`. -/
def Combination {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (y : Fin n → M) : Prop :=
  ∃ (q : ℕ) (s : Fin q → Fin n → R) (z : Fin q → M),
    (∀ l, A *ᵥ s l = 0) ∧ ∀ i, y i = ∑ l, s l i • z l

/-- The same with the matrix `S` whose columns are the `s_l`: `A S = 0` and `y = S z`. -/
theorem combination_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (y : Fin n → M) :
    Combination A y ↔ ∃ (q : ℕ) (S : Matrix (Fin n) (Fin q) R) (z : Fin q → M),
      A * S = 0 ∧ y = act S z := by
  constructor
  · rintro ⟨q, s, z, hs, hy⟩
    refine ⟨q, fun i l => s l i, z, ?_, funext hy⟩
    ext j l
    exact congrFun (hs l) j
  · rintro ⟨q, S, z, hS, rfl⟩
    refine ⟨q, fun l i => S i l, z, fun l => ?_, fun i => rfl⟩
    funext j
    exact congrFun (congrFun hS j) l

/-- Step 1: over a flat module every solution is a combination of solutions in the ring. -/
theorem of_flat [Module.Flat R M] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) (y : Fin n → M)
    (hy : act A y = 0) : Combination A y := by
  classical
  -- the exact sequence `S ⊗ M → Rⁿ ⊗ M → I ⊗ M → 0`
  let f : (Fin n → R) →ₗ[R] (Fin m → R) := A.mulVecLin
  have hex : Function.Exact ((LinearMap.ker f.rangeRestrict).subtype.rTensor M)
      (f.rangeRestrict.rTensor M) :=
    rTensor_exact M (LinearMap.exact_subtype_ker_map _) f.surjective_rangeRestrict
  -- the element of `Rⁿ ⊗ M` that belongs to `y`
  let t : (Fin n → R) ⊗[R] M := ∑ i, Pi.single i 1 ⊗ₜ y i
  -- `I ⊗ M → Rᵐ ⊗ M` is injective, and `t` goes to `A y = 0` there
  have hinj : Function.Injective ((LinearMap.range f).subtype.rTensor M) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
  have ht : f.rangeRestrict.rTensor M t = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    change f.rTensor M t = 0
    have hcol : ∀ i, f (Pi.single i 1) = ∑ j, A j i • (Pi.single j 1 : Fin m → R) := by
      intro i
      funext k
      simp [f, Pi.single_apply]
    calc f.rTensor M t = ∑ i, (∑ j, A j i • (Pi.single j 1 : Fin m → R)) ⊗ₜ[R] y i := by
          simp only [t, map_sum, LinearMap.rTensor_tmul, hcol]
      _ = ∑ j, (Pi.single j 1 : Fin m → R) ⊗ₜ[R] act A y j := by
          simp only [act, tmul_sum, sum_tmul, tmul_smul, smul_tmul']
          exact Finset.sum_comm
      _ = 0 := by simp [hy]
  obtain ⟨x, hx⟩ := (hex _).mp ht
  obtain ⟨q, s, z, rfl⟩ := exists_sum_tmul_eq x
  refine ⟨q, fun l => s l, z, fun l => ?_, fun i => ?_⟩
  · exact congrArg Subtype.val (LinearMap.mem_ker.mp (s l).2)
  · -- read `Rⁿ ⊗ M` as `Mⁿ` and look at the entry `i`
    let entry : (Fin n → R) ⊗[R] M →ₗ[R] M :=
      (TensorProduct.lid R M).toLinearMap ∘ₗ (LinearMap.proj i).rTensor M
    have := congrArg entry hx
    simpa [entry, t, Pi.single_apply, ite_smul] using this.symm

/-- Step 2: if single equations have only combinations of solutions, then so have several, by
induction on the number of equations. -/
theorem several (h : ∀ n : ℕ, 1 ≤ n → ∀ (a : Matrix (Fin 1) (Fin n) R) (y : Fin n → M),
      act a y = 0 → Combination a y) (m : ℕ) :
    ∀ n : ℕ, 1 ≤ n → ∀ (A : Matrix (Fin (m + 1)) (Fin n) R) (y : Fin n → M),
      act A y = 0 → Combination A y := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro n hn A y hy
    -- the first equation
    obtain ⟨q, S, z, hS, rfl⟩ := (combination_iff _ _).mp
      (h n hn (fun _ => A 0) y (funext fun _ => congrFun hy 0))
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine (combination_iff _ _).mpr ⟨0, S, z, ?_, rfl⟩
      ext j l
      exact l.elim0
    · -- the other equations are equations for `z`
      let A' : Matrix (Fin (m + 1)) (Fin n) R := fun j => A j.succ
      have hz : act (A' * S) z = 0 := by
        rw [act_mul]
        exact funext fun j => congrFun hy j.succ
      obtain ⟨k, T, w, hT, rfl⟩ := (combination_iff _ _).mp (ih q hq (A' * S) z hz)
      refine (combination_iff _ _).mpr ⟨k, S * T, w, ?_, (act_mul S T w).symm⟩
      rw [← Matrix.mul_assoc]
      ext j l
      refine Fin.cases ?_ (fun j => ?_) j
      · have h0 : ∀ i, (A * S) 0 i = 0 := fun i => congrFun (congrFun hS 0) i
        simp [Matrix.mul_apply (M := A * S), h0]
      · exact congrFun (congrFun hT j) l

/-- Step 3: the condition for systems makes `f ⊗ 1` injective for every injective `f`. -/
theorem back {N B : Type*} [AddCommGroup N] [Module R N] [AddCommGroup B] [Module R B]
    (h : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (A : Matrix (Fin m) (Fin n) R) (y : Fin n → M),
      act A y = 0 → Combination A y)
    (f : N →ₗ[R] B) (hf : Function.Injective f) : Function.Injective (f.rTensor M) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, a, m, rfl⟩ := exists_sum_tmul_eq x
  have hx' : ∑ i, f (a i) ⊗ₜ[R] m i = 0 := by simpa using hx
  obtain ⟨p, q, b', z, c, hm, hb⟩ := (Vanish.vanish (fun i => f (a i)) m).mp hx'
  let C : Matrix (Fin n) (Fin q) R := fun i j => c (Fin.castAdd p i) j
  let D : Matrix (Fin p) (Fin q) R := fun k j => c (Fin.natAdd n k) j
  have hC : m = act C z := funext fun i => by simpa [act, C] using hm (Fin.castAdd p i)
  have hD : act D z = 0 := funext fun k => by simpa [act, D] using (hm (Fin.natAdd n k)).symm
  have hsum : ∀ j, ∑ i, C i j • f (a i) + ∑ k, D k j • b' k = 0 := fun j => by
    simpa [Fin.sum_univ_add] using hb j
  -- `z = S w` with `D S = 0`
  obtain ⟨r, S, w, hS, hz⟩ : ∃ (r : ℕ) (S : Matrix (Fin q) (Fin r) R) (w : Fin r → M),
      D * S = 0 ∧ z = act S w := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · refine ⟨q, 1, z, ?_, ?_⟩
      · ext k
        exact k.elim0
      · funext i
        simp [act, Matrix.one_apply, ite_smul]
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · exact ⟨0, 0, z, by simp, funext fun i => i.elim0⟩
      · exact (combination_iff _ _).mp (h p q hp hq D z hD)
  -- multiply by `S_{jl}` and add over `j`
  have hN : ∀ l, ∑ i, (C * S) i l • a i = 0 := by
    intro l
    apply hf
    have h1 : ∑ i, (C * S) i l • f (a i) + ∑ k, (D * S) k l • b' k = 0 := by
      calc ∑ i, (C * S) i l • f (a i) + ∑ k, (D * S) k l • b' k
          = ∑ j, S j l • (∑ i, C i j • f (a i) + ∑ k, D k j • b' k) := by
            simp only [Matrix.mul_apply, Finset.sum_smul, smul_add, Finset.smul_sum,
              Finset.sum_add_distrib, smul_smul]
            congr 1 <;>
            · rw [Finset.sum_comm]
              simp only [mul_comm]
        _ = 0 := by simp [hsum]
    simpa [hS] using h1
  have hmw : m = act (C * S) w := by rw [act_mul, ← hz, hC]
  calc ∑ i, a i ⊗ₜ[R] m i = ∑ i, a i ⊗ₜ[R] ∑ l, (C * S) i l • w l := by
        conv_lhs => rw [hmw]
        rfl
    _ = ∑ l, (∑ i, (C * S) i l • a i) ⊗ₜ[R] w l := by
        simp only [tmul_sum, sum_tmul, tmul_smul, smul_tmul']
        exact Finset.sum_comm
    _ = 0 := by simp [hN]

variable (R M) in
/-- `mod.lost.flat-equations.proof`: (a) `M` is flat; (b) every solution in `M` of a system of
linear equations over `R` is a combination of solutions in the ring; (c) the same for single
equations.  These are equivalent. -/
theorem flat_equations :
    List.TFAE [
      Module.Flat R M,
      ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → ∀ (A : Matrix (Fin m) (Fin n) R) (y : Fin n → M),
        (∀ j, ∑ i, A j i • y i = 0) →
          ∃ (q : ℕ) (s : Fin q → Fin n → R) (z : Fin q → M),
            (∀ l, A *ᵥ s l = 0) ∧ ∀ i, y i = ∑ l, s l i • z l,
      ∀ n : ℕ, 1 ≤ n → ∀ (a : Fin n → R) (y : Fin n → M), ∑ i, a i • y i = 0 →
          ∃ (q : ℕ) (s : Fin q → Fin n → R) (z : Fin q → M),
            (∀ l, ∑ i, a i * s l i = 0) ∧ ∀ i, y i = ∑ l, s l i • z l] := by
  tfae_have 1 → 2 := fun _ m n _ _ A y hy => of_flat A y (funext hy)
  tfae_have 2 → 3 := fun h n hn a y hy => by
    obtain ⟨q, s, z, hs, hz⟩ := h 1 n le_rfl hn (fun _ => a) y (fun _ => hy)
    exact ⟨q, s, z, fun l => congrFun (hs l) 0, hz⟩
  tfae_have 3 → 2 := fun h m n hm hn A y hy => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
    refine several (fun n hn a y hy => ?_) m n hn A y (funext hy)
    obtain ⟨q, s, z, hs, hz⟩ := h n hn (a 0) y (congrFun hy 0)
    refine ⟨q, s, z, fun l => funext fun j => ?_, hz⟩
    rw [Subsingleton.elim j 0]
    exact hs l
  tfae_have 2 → 1 := fun h => by
    rw [Module.Flat.iff_rTensor_preserves_injective_linearMap'.{u}]
    intro N B _ _ _ _ f hf
    exact back (fun m n hm hn A y hy => h m n hm hn A y (congrFun hy)) f hf
  tfae_finish

end Arche.Lessons.Next.N9Lost.FlatEquations
