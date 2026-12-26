import Arche.Lessons.Next.LinCanonical.Square

namespace Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Join
open Arche.Lessons.Next.LinCanonical.Square Arche.Lessons.Operator
open Module LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n l : ℕ}

def Rows (T : End K V) (m : Fin n → ℕ) : Prop :=
  ∃ (v : Fin n → V) (b : Basis (Chains.Idx m) K V),
    (∀ i, (T ^ m i) (v i) = 0) ∧ ∀ i j, b ⟨i,j⟩ = (T ^ j.val) (v i)

variable {T : End K V} {m : Fin n → ℕ}

lemma ranks (h : Rows T m) (k : ℕ) : rk T k = ∑ i, (m i - k) := by
  obtain ⟨v,b,hv,hb⟩ := h
  exact Chains.tailRank T m v hv b hb k

lemma drops (h : Rows T m) (k : ℕ) : fall T (k+1) = Chains.count m (k+1) := by
  obtain ⟨v,b,hv,hb⟩ := h
  rw [fall, Nat.add_sub_cancel]
  exact (Chains.lengths T m v hv b hb k).1.symm

variable [FiniteDimensional K V]

lemma nil (h : Rows T m) : IsNilpotent T := by
  refine ⟨∑ i, m i, ?_⟩
  have H := ranks h (∑ i, m i)
  rw [Finset.sum_eq_zero (fun i hi => Nat.sub_eq_zero_of_le
    (Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hi))] at H
  exact range_eq_bot.mp (Submodule.finrank_eq_zero.mp H)

lemma join (h : Rows T m) (u : Fin l → ℕ) (hu : ∀ i, 0 < u i)
    (pair : ∀ k : ℕ, ∑ i, (u i - 2*k) = ∑ j, (m j - k)) :
    ∃ S : End K V, S ^ 2 = T ∧ Rows S u := by
  have dim : ∑ i, u i = finrank K V := by
    rw [← rk_zero T, ranks h]
    simpa using pair 0
  obtain ⟨R,v,b,hv,hb⟩ := exists_rows (K := K) (V := V) u hu dim
  have r : Rows R u := ⟨v,b,hv,hb⟩
  have eq (k : ℕ) : rk (R^2) k = rk T k := by
    rw [show rk (R^2) k = rk R (2*k) by rw [rk,rk,pow_mul], ranks r, ranks h, pair]
  obtain ⟨P,hP⟩ := similar_of_ranks ((nil r).pow_of_pos (by decide : (2 : ℕ) ≠ 0)) (nil h) eq
  let S := P.toLinearMap ∘ₗ R ∘ₗ P.symm.toLinearMap
  have key (k : ℕ) (x : V) : (S ^ k) (P x) = P ((R ^ k) x) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,ih]
      simp [S]
  exact ⟨S, (root_of_similar P hP rfl).symm, P ∘ v, b.map P,
    fun i => by simp [key,hv],fun i j => by simp [key,hb]⟩

theorem which_have_roots (A B C D E : End K V) :
    (Rows A ![2] → ¬ ∃ S : End K V, S ^ 2 = A) ∧
    (Rows B ![2,1] → ∃ S : End K V, S ^ 2 = B ∧ Rows S ![3]) ∧
    (Rows C ![3,1] → ¬ ∃ S : End K V, S ^ 2 = C) ∧
    (Rows D ![2,2] → ∃ S : End K V, S ^ 2 = D ∧ Rows S ![4]) ∧
    (Rows E ![3,2,1] → ∃ S : End K V, S ^ 2 = E ∧ Rows S ![5,1]) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rintro h ⟨S,rfl⟩
    have H := necessary S 1 le_rfl (by rw [drops h 0, drops h 1]; decide)
    rw [drops h 0] at H
    exact (by decide : ¬ Even (Chains.count ![2] 1)) H
  · intro h
    apply join h _ (by decide)
    intro k
    simp [Fin.sum_univ_two]
    omega
  · rintro h ⟨S,rfl⟩
    have H := necessary S 2 (by decide) (by rw [drops h 1, drops h 2]; decide)
    rw [drops h 1] at H
    exact (by decide : ¬ Even (Chains.count ![3,1] 2)) H
  · intro h
    apply join h _ (by decide)
    intro k
    simp [Fin.sum_univ_two]
    omega
  · intro h
    apply join h _ (by decide)
    intro k
    simp [Fin.sum_univ_succ]
    omega

end Arche.Lessons.Astra.ClaimsDevLinCanonicalSquaresAFewZeros2.Join
