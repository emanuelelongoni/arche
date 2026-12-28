import Mathlib
namespace Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Carry
open Subgroup
variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

theorem oneCyclic (S : Sylow p G) (h : IsCyclic S) (T : Sylow p G) : IsCyclic T :=
  isCyclic_of_surjective (S.equiv T) (S.equiv T).surjective

theorem inside (S T : Sylow p G) (H : Subgroup G) (a : S.toSubgroup ≤ H)
    (b : T.toSubgroup ≤ H) :
    ∃ g ∈ H, S.toSubgroup.map (MulAut.conj g).toMonoidHom = T.toSubgroup := by
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq H (S.subtype a) (T.subtype b)
  rw [Sylow.smul_subtype] at hg
  exact ⟨g,g.property,congrArg Sylow.toSubgroup (Sylow.subtype_injective hg)⟩

open DihedralGroup

theorem element :
    (∀ (S : Sylow p G) (x : G) (k : ℕ), orderOf x = p^k → ∃ g : G, g*x*g⁻¹ ∈ S) ∧
    ∃ S : Sylow 2 (DihedralGroup 5), S.toSubgroup = zpowers (sr 0) ∧
      orderOf (sr (1 : ZMod 5)) = 2 ∧ sr 1 ∉ S := by
  constructor
  · intro S x k hx
    have h : IsPGroup p (zpowers x) := IsPGroup.of_card (n := k) (by rwa [Nat.card_zpowers])
    obtain ⟨T,ht⟩ := h.exists_le_sylow
    obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G T S
    rw [← hg]
    exact ⟨g,show g*x*g⁻¹ ∈ T.toSubgroup.map (MulAut.conj g).toMonoidHom from
      ⟨x,ht (mem_zpowers x),rfl⟩⟩
  · let y := sr (0 : ZMod 5)
    have hc : Nat.card (zpowers y) = 2 ^ (Nat.card (DihedralGroup 5)).factorization 2 := by
      rw [Nat.card_zpowers,orderOf_sr,Nat.card_eq_fintype_card,DihedralGroup.card]
      norm_num [Nat.factorization_mul (by decide : 2 ≠ 0) (by decide : 5 ≠ 0),
        Nat.prime_two.factorization_self,Nat.factorization_eq_zero_of_not_dvd (by decide : ¬2 ∣ 5)]
    refine ⟨Sylow.ofCard (zpowers y) hc,rfl,orderOf_sr _,?_⟩
    change sr 1 ∉ zpowers y
    intro hm
    have le : zpowers y ≤ centralizer ({y} : Set (DihedralGroup 5)) :=
      zpowers_le.mpr (mem_centralizer_iff.mpr (by simp))
    have e := mem_centralizer_iff.mp (le hm) y (Set.mem_singleton _)
    exact (by decide : y * sr 1 ≠ sr 1 * y) e

def EveryFive (G : Type*) [Group G] : Prop :=
  ∀ A B : Subgroup G, Nat.card A = 5 → Nat.card B = 5 →
    ∃ g : G, A.map (MulAut.conj g).toMonoidHom = B

lemma forceFive (h : Nat.card G = 35 ∨ Nat.card G = 60) : EveryFive G := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have make (H : Subgroup G) (hc : Nat.card H = 5) : ∃ P : Sylow 5 G, P.toSubgroup = H := by
    have hp : IsPGroup 5 H := IsPGroup.of_card (n := 1) (by rwa [pow_one])
    have ni : ¬5 ∣ H.index := by rw [index_eq_card_div,hc]; rcases h with e|e <;> rw [e] <;> decide
    exact ⟨hp.toSylow ni,rfl⟩
  intro A B a b
  obtain ⟨S,rfl⟩ := make A a
  obtain ⟨T,rfl⟩ := make B b
  obtain ⟨g,e⟩ := MulAction.exists_smul_eq G S T
  exact ⟨g,congrArg Sylow.toSubgroup e⟩

abbrev Pairs (m : ℕ) := Multiplicative (ZMod 5) × Multiplicative (ZMod m)

lemma failFive (m : ℕ) [NeZero m] (t : ZMod m) (ne : t ≠ 0) (kill : 5 • t = 0) :
    ¬ EveryFive (Pairs m) := by
  let x : Pairs m := (Multiplicative.ofAdd 1,1)
  let y : Pairs m := (1,Multiplicative.ofAdd t)
  have hx : Nat.card (zpowers x) = 5 := by
    rw [Nat.card_zpowers]
    apply @orderOf_eq_prime _ _ _ 5 ⟨by decide⟩
    · exact Prod.ext (by change (Multiplicative.ofAdd (1 : ZMod 5))^5 = 1;decide) (one_pow _)
    · exact fun h => (by decide : (1 : ZMod 5) ≠ 0) (congrArg (fun u : Pairs m => u.1.toAdd) h)
  have hy : Nat.card (zpowers y) = 5 := by
    rw [Nat.card_zpowers]
    apply @orderOf_eq_prime _ _ _ 5 ⟨by decide⟩
    · exact Prod.ext (one_pow _) (congrArg Multiplicative.ofAdd kill)
    · exact fun h => ne (congrArg (fun u : Pairs m => u.2.toAdd) h)
  intro h
  obtain ⟨g,hg⟩ := h _ _ hx hy
  have mem := mem_zpowers y
  rw [← hg] at mem
  obtain ⟨u,hu,he⟩ := mem
  change g * u * g⁻¹ = y at he
  rw [mul_comm g,mul_inv_cancel_right] at he
  have he' : zpowers x ≤ (MonoidHom.snd _ _).ker := zpowers_le.mpr rfl
  have e := he' hu
  rw [he,MonoidHom.mem_ker] at e
  exact ne (congrArg Multiplicative.toAdd e)

theorem five :
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 35 ∨ Nat.card G = 60 → EveryFive G) ∧
    Nat.card (Pairs 15) = 75 ∧ ¬ EveryFive (Pairs 15) ∧
    Nat.card (Pairs 20) = 100 ∧ ¬ EveryFive (Pairs 20) := by
  refine ⟨fun _ _ _ => forceFive,?_,failFive 15 3 (by decide) (by decide),
    ?_,failFive 20 4 (by decide) (by decide)⟩ <;>
    simp [Pairs]

end Arche.Lessons.Astra.ClaimsGrpSylowConjugacy1.Carry
