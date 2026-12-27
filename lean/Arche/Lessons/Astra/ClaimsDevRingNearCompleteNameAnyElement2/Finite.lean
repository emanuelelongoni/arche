import Arche.Lessons.Next.N1Near.OneAndAHalf

namespace Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Finite
open Arche.Lessons.Next.N1Near

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The coefficients give a finite sum with all the prescribed local classes. -/
def Patch (P : Set (Ideal R)) (x : P → M) : Prop :=
  ∃ (s : Finset P) (e : P → R), (∀ i, i ∈ s) ∧
    ∀ i : P, (∑ j ∈ s, e j • x j) - x i ∈ i.val • (⊤ : Submodule R M)

theorem why_finitely_many :
    (∀ (I : Ideal R) (a : R), a ∈ I →
      (I.map (Ideal.Quotient.mk (Ideal.span {a}))).comap (Ideal.Quotient.mk (Ideal.span {a})) = I) ∧
    (∀ (P : Set (Ideal R)), P.Finite → (∀ i ∈ P, i.IsMaximal) →
      ∀ x : P → M, Patch P x) ∧
    (∀ p : ℕ, p.Prime → (Ideal.span {(p : ℤ)}).IsMaximal) ∧
    (¬ ∃ z : ℤ, ∀ p : ℕ, p.Prime → (p : ℤ) ∣ z - (if p = 2 then 1 else 0)) ∧
    (∀ I : Ideal R, I.FG →
      (∀ (P : Ideal R) [P.IsMaximal],
        ∃ g, I.map (algebraMap R (Localization.AtPrime P)) = Ideal.span {g}) →
      ∀ a ∈ I, {P : Ideal R | P.IsMaximal ∧ a ∈ P}.Finite →
      ∃ b ∈ I, I = Ideal.span {a,b}) := by
  classical
  refine ⟨?_,?_,?_,?_,OneAndAHalf.oneAndAHalf⟩
  · intro I a ha
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, sup_eq_left,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, Ideal.span_singleton_le_iff_mem]
    exact ha
  · intro P hf hm x
    let : Fintype P := hf.fintype
    have hc : Pairwise fun i j : P => IsCoprime i.val j.val := fun i j h =>
      Ideal.isCoprime_iff_sup_eq.mpr ((hm _ i.property).coprime_of_ne
        (hm _ j.property) (Subtype.val_injective.ne h))
    have hex (i : P) : ∃ e : R, e - 1 ∈ i.val ∧ ∀ j : P, j ≠ i → e ∈ j.val := by
      obtain ⟨e,he⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun j : P => j.val) hc
        (fun j => if j = i then 1 else 0)
      exact ⟨e,by simpa using he i,fun j h => by simpa [h] using he j⟩
    choose e h1 h0 using hex
    refine ⟨Finset.univ,e,Finset.mem_univ,fun i => ?_⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), add_sub_right_comm,
      ← one_smul R (x i)] -- isolate the diagonal term
    simp only [smul_smul, mul_one]
    rw [← sub_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem_smul (h1 i) trivial)
      (Submodule.sum_mem _ fun j hj => Submodule.smul_mem_smul
        (h0 j i (Finset.ne_of_mem_erase hj).symm) trivial)
  · intro p hp
    exact PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  · rintro ⟨z,h⟩
    have hn : z ≠ 0 := by
      intro hz
      have he := h 2 Nat.prime_two
      norm_num [hz] at he
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (z.natAbs + 3)
    have hd : (p : ℤ) ∣ z := by simpa [show p ≠ 2 by omega] using h p hpr
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natCast_dvd.mp hd)
    omega

end Arche.Lessons.Astra.ClaimsDevRingNearCompleteNameAnyElement2.Finite
