import Mathlib

namespace Trial

open Multiplicative Subgroup

structure SubgroupQuotient (G : Type*) [Group G] where
  num : Subgroup G
  den : Subgroup G
  den_le_num : den ≤ num
  den_normal : (den.subgroupOf num).Normal

instance {G : Type*} [Group G] (q : SubgroupQuotient G) :
    (q.den.subgroupOf q.num).Normal :=
  q.den_normal

abbrev SubgroupQuotient.Quot {G : Type*} [Group G] (q : SubgroupQuotient G) :=
  q.num ⧸ q.den.subgroupOf q.num

def SubgroupQuotient.diag {G : Type*} [Group G] (A : Subgroup G) : SubgroupQuotient G :=
  ⟨A, A, le_rfl, by rw [subgroupOf_self]; infer_instance⟩

def SubgroupQuotient.one (G : Type*) [Group G] : SubgroupQuotient G :=
  ⟨⊥, ⊥, bot_le, by rw [subgroupOf_self]; infer_instance⟩

def Perspective {G : Type*} [Group G] (q r : SubgroupQuotient G) : Prop :=
  (r.num ≤ q.num ∧ q.num = q.den ⊔ r.num ∧ r.den = q.den ⊓ r.num) ∨
    (q.num ≤ r.num ∧ q.den = r.den ⊓ q.num ∧ r.num = r.den ⊔ q.num)

def Projective {G : Type*} [Group G] (q r : SubgroupQuotient G) : Prop :=
  Relation.ReflTransGen Perspective q r

abbrev C4 : Type := Multiplicative (ZMod 4)
def g : C4 := ofAdd 1
def qC4 : SubgroupQuotient C4 := ⟨⊤, zpowers (g ^ 2), le_top, inferInstance⟩
def qSq : SubgroupQuotient C4 := ⟨zpowers (g ^ 2), ⊥, bot_le, inferInstance⟩

abbrev C1 : Type := Multiplicative (ZMod 1)
abbrev C2 : Type := Multiplicative (ZMod 2)
abbrev C3 : Type := Multiplicative (ZMod 3)
abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

def falseClaim : Prop :=
  ∀ (G : Type) [Group G] (q r : SubgroupQuotient G),
    Nonempty (q.Quot ≃* r.Quot) → Projective q r

theorem main :
    (Set.univ : Set C4) = {1, g, g ^ 2, g ^ 3} ∧
    Nat.card qC4.Quot = 2 ∧
    Nat.card qSq.Quot = 2 ∧
    Nonempty (qC4.Quot ≃* qSq.Quot) ∧
    (⊥ : Subgroup C4) < zpowers (g ^ 2) ∧
    zpowers (g ^ 2) < (⊤ : Subgroup C4) ∧
    (∀ H K : Subgroup C4, H ≤ K ∨ K ≤ H) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (H ≤ K → H ⊔ K = K ∧ H ⊓ K = H) ∧
        (K ≤ H → H ⊔ K = H ∧ H ⊓ K = K)) ∧
    (∀ q r : SubgroupQuotient C4, q.den ≠ q.num → Perspective q r → q = r) ∧
    (∀ q r : SubgroupQuotient C4, q.den ≠ q.num → Projective q r → q = r) ∧
    qC4 ≠ qSq ∧
    ¬ Projective qC4 qSq ∧
    (∀ q : SubgroupQuotient C1, q.den = q.num) ∧
    (∀ q : SubgroupQuotient C2, q.den ≠ q.num → q.num = ⊤ ∧ q.den = ⊥) ∧
    (∀ q : SubgroupQuotient C3, q.den ≠ q.num → q.num = ⊤ ∧ q.den = ⊥) ∧
    (∀ (G : Type*) [Group G] (A : Subgroup G),
      Projective (SubgroupQuotient.diag A) (SubgroupQuotient.one G)) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 4 →
      ∀ q r : SubgroupQuotient G, Nonempty (q.Quot ≃* r.Quot) → Projective q r) ∧
    (∀ q r : SubgroupQuotient V4,
      Nat.card q.Quot = 2 → Nat.card r.Quot = 2 → Projective q r) ∧
    ¬ falseClaim := by
  sorry

end Trial
