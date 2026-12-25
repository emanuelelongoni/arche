import Arche.Lessons.Catalogue.Sylow.MaximalPSubgroups
import Arche.Lessons.Sylow.FixedAmongConjugates
import Mathlib.Tactic

/-! # The Sylow theorems, collected

A Sylow subgroup is a maximal `p`-subgroup, `MaximalPSubgroups.IsSylow`. No step uses the theorem
that a subgroup of order `p ^ n` exists. -/

namespace Arche.Lessons.Catalogue.Sylow.SylowTheoremsCollected

open Subgroup MulAction MaximalPSubgroups

variable {G : Type*} [Group G] {p n m : ℕ}

/-- The conjugate `gSg⁻¹`. -/
abbrev conj (g : G) (S : Subgroup G) : Subgroup G := S.map (MulAut.conj g).toMonoidHom

/-- The number of maximal `p`-subgroups is the number of Mathlib's Sylow subgroups. -/
lemma card_eq [Finite G] [Fact p.Prime] :
    Nat.card {P : Subgroup G // IsSylow p P} = Nat.card (Sylow p G) := by
  refine (Nat.card_congr (Equiv.ofBijective
    (fun P : Sylow p G => (⟨P, (isSylow_iff _).mpr ⟨P, rfl⟩⟩ : {P : Subgroup G // IsSylow p P}))
    ⟨fun P Q h => Sylow.ext (congrArg Subtype.val h), ?_⟩)).symm
  rintro ⟨P, hP⟩
  obtain ⟨S, rfl⟩ := (isSylow_iff P).mp hP
  exact ⟨S, rfl⟩

/-- Every `p`-subgroup lies in a conjugate of a given Sylow subgroup. -/
lemma containment [Finite G] (hp : p.Prime) {S T : Subgroup G} (hS : IsSylow p S)
    (hT : PowerOrder p T) : ∃ g : G, T ≤ conj g S := by
  have := Fact.mk hp
  obtain ⟨S, rfl⟩ := (isSylow_iff S).mp hS
  obtain ⟨g, hg⟩ := (Arche.Lessons.Sylow.FixedAmongConjugates.conjugacy S).2.1 T
    (IsPGroup.iff_card.mpr hT)
  exact ⟨g, hg⟩

lemma conjugacy [Finite G] (hp : p.Prime) {S T : Subgroup G} (hS : IsSylow p S)
    (hT : IsSylow p T) : ∃ g : G, T = conj g S := by
  obtain ⟨g, hg⟩ := containment hp hS hT.1
  exact ⟨g, (hT.2 _ (image (MulAut.conj g) hS).1 hg).symm⟩

/-- The three statements on the number of Sylow subgroups. -/
lemma number [Finite G] (hp : p.Prime) (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m)
    {S : Subgroup G} (hS : IsSylow p S) :
    Nat.card {P : Subgroup G // IsSylow p P} = (normalizer (S : Set G)).index ∧
    Nat.card {P : Subgroup G // IsSylow p P} ≡ 1 [MOD p] ∧
    Nat.card {P : Subgroup G // IsSylow p P} ∣ m := by
  have := Fact.mk hp
  have order := (full_order hp hG hm).1 S hS
  have ix : S.index = m := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := S))
    rw [card_mul_index, order, hG]
  obtain ⟨S, rfl⟩ := (isSylow_iff S).mp hS
  obtain ⟨one, -, trans⟩ := Arche.Lessons.Sylow.FixedAmongConjugates.conjugacy S
  have all : orbit G S = Set.univ := by
    ext R
    obtain ⟨g, hg⟩ := trans R
    exact iff_of_true ⟨g, hg.symm⟩ (Set.mem_univ _)
  have size : Nat.card (orbit G S) = Nat.card (Sylow p G) := by
    rw [all]; exact Nat.card_congr (Equiv.Set.univ _)
  have count : Nat.card (Sylow p G) = (normalizer (S : Set G)).index := by
    rw [← size, ← S.stabilizer_eq_normalizer, index_eq_card,
      Nat.card_congr (orbitEquivQuotientStabilizer G S)]
  rw [card_eq]
  refine ⟨count, size ▸ one, ?_⟩
  rw [count, ← ix]
  exact index_dvd_of_le (le_normalizer (H := S.toSubgroup))

/-- The Sylow theorems for a finite group of order `p ^ n * m`, `p` a prime not dividing `m`.
Atom: `grp.sylow.sylow-theorems.proof-assemble`. -/
theorem certificate (hp : p.Prime) (hfin : Finite G)
    (hG : Nat.card G = p ^ n * m) (hm : ¬ p ∣ m) :
    -- 1. existence and order
    ((∃ S : Subgroup G, Nat.card S = p ^ n) ∧
      ∀ S : Subgroup G, Nat.card S = p ^ n ↔ IsSylow p S) ∧
    -- 2. conjugacy and containment
    ((∀ S T : Subgroup G, IsSylow p S → IsSylow p T → ∃ g : G, T = conj g S) ∧
      (∃ S : Subgroup G, {P : Subgroup G | IsSylow p P} = Set.range fun g : G => conj g S) ∧
      (∀ T : Subgroup G, PowerOrder p T → ∃ P : Subgroup G, IsSylow p P ∧ T ≤ P) ∧
      ∀ S T : Subgroup G, IsSylow p S → PowerOrder p T → ∃ g : G, T ≤ conj g S) ∧
    -- 3. number
    (∀ S : Subgroup G, IsSylow p S →
      Nat.card {P : Subgroup G // IsSylow p P} = (normalizer (S : Set G)).index ∧
      Nat.card {P : Subgroup G // IsSylow p P} ≡ 1 [MOD p] ∧
      Nat.card {P : Subgroup G // IsSylow p P} ∣ m) ∧
    -- 4. normal exactly when alone
    (∀ S : Subgroup G, IsSylow p S →
      (S.Normal ↔ Nat.card {P : Subgroup G // IsSylow p P} = 1) ∧
      (S.Normal → (∀ T : Subgroup G, PowerOrder p T → T ≤ S) ∧
        ∀ x : G, (∃ k, orderOf x = p ^ k) → x ∈ S)) := by
  obtain ⟨S₀, hS₀, -⟩ := exists_above (p := p) (⊥ : Subgroup G) ⟨0, by simp⟩
  have order := full_order hp hG hm
  refine ⟨⟨⟨S₀, order.1 S₀ hS₀⟩, fun S => (order.2 S).symm⟩,
    ⟨fun S T hS hT => conjugacy hp hS hT, ⟨S₀, ?_⟩, exists_above,
      fun S T hS hT => containment hp hS hT⟩,
    fun S hS => number hp hG hm hS, fun S hS => ⟨⟨fun hn => ?_, fun h => ?_⟩, fun hn => ?_⟩⟩
  · ext P
    constructor
    · intro hP
      obtain ⟨g, hg⟩ := conjugacy hp hS₀ hP
      exact ⟨g, hg.symm⟩
    · rintro ⟨g, rfl⟩
      exact image _ hS₀
  · -- from normal to alone, by conjugacy
    rw [Nat.card_eq_one_iff_exists]
    refine ⟨⟨S, hS⟩, fun Q => Subtype.ext ?_⟩
    obtain ⟨g, hg⟩ := conjugacy hp hS Q.2
    exact hg.trans (normal_iff_map_conj_eq.mp hn g)
  · -- from alone to normal, since a conjugate of `S` is a Sylow subgroup
    obtain ⟨A, hA⟩ := Nat.card_eq_one_iff_exists.mp h
    refine normal_iff_map_conj_eq.mpr fun g => ?_
    exact congrArg Subtype.val ((hA ⟨_, image (MulAut.conj g) hS⟩).trans (hA ⟨S, hS⟩).symm)
  · have incl : ∀ T : Subgroup G, PowerOrder p T → T ≤ S := by
      intro T hT
      obtain ⟨Q, hQ, le⟩ := exists_above T hT
      obtain ⟨g, hg⟩ := conjugacy hp hS hQ
      rwa [hg, show conj g S = S from normal_iff_map_conj_eq.mp hn g] at le
    refine ⟨incl, ?_⟩
    rintro x ⟨k, hk⟩
    exact incl (zpowers x) ⟨k, (Nat.card_zpowers x).trans hk⟩ (mem_zpowers x)

end Arche.Lessons.Catalogue.Sylow.SylowTheoremsCollected
