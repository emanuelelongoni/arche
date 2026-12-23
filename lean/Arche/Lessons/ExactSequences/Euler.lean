import Mathlib

namespace Arche.Lessons.ExactSequences.Euler

open Function
open Module Finset
variable {K : Type*} [Field K]
variable {A : Type*} [AddCommGroup A] [Module K A]
variable {B : Type*} [AddCommGroup B] [Module K B]
variable {C : Type*} [AddCommGroup C] [Module K C]

private theorem degree [FiniteDimensional K B] (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (h : f.range ≤ g.ker) :
    (finrank K B : ℤ) - finrank K (g.ker ⧸ (f.range.comap g.ker.subtype)) =
      (finrank K g.range : ℤ) + finrank K f.range := by
  have rank := g.finrank_range_add_finrank_ker
  let S := f.range.comap g.ker.subtype
  have quot := S.finrank_quotient_add_finrank
  have eq : S.map g.ker.subtype = f.range := by
    rw [Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr h]
  have same : finrank K S = finrank K f.range := by
    rw [← eq]
    exact (S.equivMapOfInjective g.ker.subtype g.ker.subtype_injective).finrank_eq
  change (finrank K B : ℤ) - finrank K (g.ker ⧸ S) = _
  omega

-- Number any finite interval from its lowest degree, with zero outer maps.
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
  [∀ n, FiniteDimensional K (V n)] (d : ∀ n, V (n+1) →ₗ[K] V n)

noncomputable def homDim (n : ℕ) := finrank K ((d n).ker ⧸
  ((d (n+1)).range.comap (d n).ker.subtype))

/-- mod.exact.euler.proof. The two boundary ranks telescope on any finite
window with zero outer differentials. -/
theorem certificate (N : ℕ) (dd : ∀ n, (d (n+1)).range ≤ (d n).ker)
    (lo : d 0 = 0) (hi : d N = 0) :
    let χ := ∑ n ∈ range N, (-1 : ℤ)^n * finrank K (V (n+1))
    χ = ∑ n ∈ range N, (-1 : ℤ)^n * homDim V d n ∧
    ((∀ n, Exact (d (n+1)) (d n)) → χ = 0) := by
  let r (n : ℕ) := (-1 : ℤ)^n * finrank K (d n).range
  have eq : (∑ n ∈ range N, (-1 : ℤ)^n * finrank K (V (n+1))) =
      ∑ n ∈ range N, (-1 : ℤ)^n * homDim V d n := by
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    calc
      _ = ∑ n ∈ range N, (r n - r (n+1)) := by
        apply sum_congr rfl
        intro n _
        unfold homDim r
        rw [← mul_sub,degree _ _ (dd n),pow_succ]
        ring
      _ = 0 := by
        rw [sum_range_sub']
        unfold r
        rw [lo,hi,LinearMap.range_zero,LinearMap.range_zero]
        simp
  refine ⟨eq,fun ex => eq.trans (sum_eq_zero fun n _ => ?_)⟩
  have same := LinearMap.exact_iff.mp (ex n)
  unfold homDim
  rw [← same,Submodule.comap_subtype_self]
  have h := (⊤ : Submodule K (d n).ker).finrank_quotient_add_finrank
  rw [finrank_top] at h
  have zero : finrank K (↥(d n).ker ⧸ (⊤ : Submodule K (d n).ker)) = 0 := by omega
  rw [zero]; simp

/-- mod.exact.euler.proof, step 2. Add the degreewise dimensions. -/
theorem additive (N : ℕ) (a b c : ℕ → ℕ)
    (rows : ∀ n < N, ∃ (X Y Z : Type*) (_ : AddCommGroup X) (_ : AddCommGroup Y)
      (_ : AddCommGroup Z) (_ : Module K X) (_ : Module K Y) (_ : Module K Z)
      (_ : FiniteDimensional K Y) (f : X →ₗ[K] Y) (g : Y →ₗ[K] Z),
      Injective f ∧ Exact f g ∧ Surjective g ∧
      a n = finrank K X ∧ b n = finrank K Y ∧ c n = finrank K Z) :
    (∑ n ∈ range N, (-1 : ℤ)^n * b n) =
      (∑ n ∈ range N, (-1 : ℤ)^n * a n) + ∑ n ∈ range N, (-1 : ℤ)^n * c n := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  obtain ⟨X,Y,Z,_,_,_,_,_,_,_,f,g,i,e,s,hx,hy,hz⟩ := rows n (mem_range.mp hn)
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.exact_iff.mp e,LinearMap.finrank_range_of_inj i,
    LinearMap.range_eq_top.mpr s,finrank_top] at h
  rw [hx,hy,hz,← h,Nat.cast_add,mul_add,add_comm]
end Arche.Lessons.ExactSequences.Euler
