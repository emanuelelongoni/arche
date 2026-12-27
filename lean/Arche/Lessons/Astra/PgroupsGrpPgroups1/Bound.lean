import Mathlib
import Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups

namespace Arche.Lessons.Astra.PgroupsGrpPgroups1.Bound

open Subgroup Arche.Lessons.PGroups.MaximalNormalAbelianInPGroups
universe u
variable {G : Type u} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]

/-- At each step append the displacement of a new generator.
Matching all displacements forces equal conjugation on the subgroup generated so far. -/
lemma recordChain
    (grow : ∀ (A B : Subgroup G) [A.Normal] [B.Normal], B < A →
      ∃ (C : Subgroup G) (x : G), C.Normal ∧ C ≤ A ∧ Nat.card C = Nat.card B * p ∧
      C = B ⊔ zpowers x ∧ ∀ g : G, x⁻¹ * (g*x*g⁻¹) ∈ B)
    (A : Subgroup G) [A.Normal] {a : ℕ} (ha : Nat.card A = p^a)
    (i : ℕ) (hi : i ≤ a) :
    ∃ B : Subgroup G, B.Normal ∧ B ≤ A ∧ Nat.card B = p^i ∧
      ∃ (T : Type u) (_ : Finite T), Nat.card T = p^(∑ j ∈ Finset.range i, j) ∧
        ∃ f : G → T, ∀ g k, f g = f k → B ≤ centralizer {g⁻¹*k} := by
  induction i with
  | zero =>
    exact ⟨⊥,inferInstance,bot_le,by simp,PUnit,inferInstance,by simp,fun _ => .unit,
      fun _ _ _ => bot_le⟩
  | succ i ih =>
    obtain ⟨B,nb,le,hb,T,ft,ht,f,hf⟩ := ih (by omega)
    have lt : B < A := lt_of_le_of_ne le (fun e => by
      have h : p^i < p^a := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mpr hi
      rw [← hb,← ha,e] at h
      exact lt_irrefl _ h)
    obtain ⟨C,x,nc,ca,hc,gen,dis⟩ := grow A B lt
    refine ⟨C,nc,ca,by rw [hc,hb,pow_succ],T × B,inferInstance,?_,
      fun g => (f g,⟨_,dis g⟩),?_⟩
    · rw [Nat.card_prod,ht,hb,Finset.sum_range_succ,pow_add]
    · intro g k eq
      rw [gen]
      apply sup_le (hf g k (congrArg Prod.fst eq))
      apply zpowers_le.mpr
      apply mem_centralizer_singleton_iff.mpr
      have he : g*x*g⁻¹ = k*x*k⁻¹ :=
        mul_left_cancel (congrArg (fun z : T × B => z.2.val) eq)
      change x * (g⁻¹*k) = g⁻¹*k*x
      calc
        _ = g⁻¹*(g*x*g⁻¹)*k := by group
        _ = g⁻¹*k*x := by rw [he]; group

end Arche.Lessons.Astra.PgroupsGrpPgroups1.Bound
