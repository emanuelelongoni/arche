import Mathlib

namespace Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared

open Subgroup
open scoped Pointwise
universe u

/-- The two arguments differ only in the case of a trivial target. -/
def Base : Prop :=
  ∀ {G : Type u} [Group G] (H K L : Subgroup G),
    ⁅⁅H,K⁆,L⁆ = ⊥ → ⁅⁅K,L⁆,H⁆ = ⊥ → ⁅⁅L,H⁆,K⁆ = ⊥

variable {G : Type u} [Group G]

lemma quotient (N : Subgroup G) [N.Normal] (H K L : Subgroup G) :
    let f := QuotientGroup.mk' N
    ⁅⁅H.map f,K.map f⁆,L.map f⁆ = ⊥ ↔ ⁅⁅H,K⁆,L⁆ ≤ N := by
  dsimp only
  rw [← map_commutator,← map_commutator,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk']

lemma modulo (h : Base.{u}) (H K L N : Subgroup G) [N.Normal]
    (ha : ⁅⁅H,K⁆,L⁆ ≤ N) (hb : ⁅⁅K,L⁆,H⁆ ≤ N) : ⁅⁅L,H⁆,K⁆ ≤ N :=
  (quotient N L H K).mp (h _ _ _ ((quotient N H K L).mpr ha) ((quotient N K L H).mpr hb))

/-- It suffices for the three subgroups to normalize N. Work in its normalizer. -/
lemma inside (h : Base.{u}) (H K L N : Subgroup G)
    (hne : H ⊔ K ⊔ L ≤ normalizer (N : Set G))
    (ha : ⁅⁅H,K⁆,L⁆ ≤ N) (hb : ⁅⁅K,L⁆,H⁆ ≤ N) : ⁅⁅L,H⁆,K⁆ ≤ N := by
  let M := normalizer (N : Set G)
  have hn : N ≤ M := le_normalizer
  have : (N.subgroupOf M).Normal := (normal_subgroupOf_iff_le_normalizer hn).mpr le_rfl
  obtain ⟨hHK,hL⟩ := sup_le_iff.mp hne
  obtain ⟨hH,hK⟩ := sup_le_iff.mp hHK
  have move {A B C : Subgroup G} (a : A ≤ M) (b : B ≤ M) (c : C ≤ M) :
      ⁅⁅A.subgroupOf M,B.subgroupOf M⁆,C.subgroupOf M⁆ ≤ N.subgroupOf M ↔
        ⁅⁅A,B⁆,C⁆ ≤ N := by
    change _ ≤ N.comap M.subtype ↔ _
    rw [← map_le_iff_le_comap,map_commutator,map_commutator,
      map_subgroupOf_eq_of_le a,map_subgroupOf_eq_of_le b,map_subgroupOf_eq_of_le c]
  exact (move hL hH hK).mp
    (modulo h _ _ _ _ ((move hH hK hL).mpr ha) ((move hK hL hH).mpr hb))

open Equiv
open scoped commutatorElement
private def two (s : Perm (Fin 4)) (hs : s*s = 1) : Subgroup (Perm (Fin 4)) where
  carrier := {u | u = 1 ∨ u = s}
  one_mem' := .inl rfl
  mul_mem' := by
    rintro u v (rfl|rfl) (rfl|rfl) <;> simp [hs]
  inv_mem' := by
    rintro u (rfl|rfl)
    · exact .inl inv_one
    · exact .inr (inv_eq_iff_mul_eq_one.mpr hs)

/-- Without normality the inclusion can fail even in S₄. -/
def Obstruction : Prop :=
  ∃ H K L : Subgroup (Perm (Fin 4)), ¬ K.Normal ∧
    ⁅⁅H,K⁆,L⁆ ≤ K ∧ ⁅⁅K,L⁆,H⁆ ≤ K ∧ ¬ ⁅⁅L,H⁆,K⁆ ≤ K

lemma obstruction : Obstruction := by
  let h : Perm (Fin 4) := swap 0 1
  let k : Perm (Fin 4) := swap 0 3 * swap 1 2
  let l : Perm (Fin 4) := swap 1 2
  let H := two h (by decide)
  let K := two k (by decide)
  let L := two l (by decide)
  have hh : h ∈ H := Or.inr rfl
  have hk : k ∈ K := Or.inr rfl
  have hl : l ∈ L := Or.inr rfl
  let T := two ⁅h,k⁆ (by decide)
  have bound : ⁅H,K⁆ ≤ T := by
    apply commutator_le.mpr
    rintro u (rfl|rfl) v (rfl|rfl) <;> simp [T,two,commutatorElement_def]
  refine ⟨H,K,L,?_,?_,?_,?_⟩
  · intro n
    have m : h*k*h⁻¹ = 1 ∨ h*k*h⁻¹ = k := n.conj_mem k hk h
    revert m
    decide +kernel
  · apply commutator_le.mpr
    intro u hu v hv
    change ⁅u,v⁆ = 1 ∨ ⁅u,v⁆ = k
    rcases bound hu with rfl|rfl <;> rcases hv with rfl|rfl <;> decide +kernel
  · have e : ⁅K,L⁆ = ⊥ := by
      apply le_bot_iff.mp
      apply commutator_le.mpr
      rintro u (rfl|rfl) v (rfl|rfl) <;> rw [mem_bot] <;> decide +kernel
    simp [e]
  · intro ne
    have m : ⁅⁅l,h⁆,k⁆ = 1 ∨ ⁅⁅l,h⁆,k⁆ = k :=
      ne (commutator_mem_commutator (commutator_mem_commutator hl hh) hk)
    revert m
    decide +kernel

def Claim (G : Type u) [Group G] : Prop :=
  Obstruction ∧
  (∀ (H K L N : Subgroup G) [N.Normal],
    ⁅⁅H,K⁆,L⁆ ≤ N → ⁅⁅K,L⁆,H⁆ ≤ N → ⁅⁅L,H⁆,K⁆ ≤ N) ∧
  (∀ H K L : Subgroup G, ⁅⁅H,K⁆,L⁆ = ⊥ → ⁅⁅K,L⁆,H⁆ = ⊥ → ⁅⁅L,H⁆,K⁆ = ⊥) ∧
  (∀ (H K L : Subgroup G) [H.Normal] [K.Normal] [L.Normal],
    ((⁅⁅H,K⁆,L⁆ : Subgroup G) : Set G) ⊆ ((⁅⁅K,L⁆,H⁆ : Subgroup G) : Set G) * ((⁅⁅L,H⁆,K⁆ : Subgroup G) : Set G)) ∧
  (∀ H K L N : Subgroup G, H ⊔ K ⊔ L ≤ normalizer (N : Set G) →
    ⁅⁅H,K⁆,L⁆ ≤ N → ⁅⁅K,L⁆,H⁆ ≤ N → ⁅⁅L,H⁆,K⁆ ≤ N) ∧
  ∀ H K L : Subgroup G, ⁅⁅H,K⁆,L⁆ = ⁅⁅K,H⁆,L⁆ ∧ ⁅⁅H,K⁆,L⁆ = ⁅L,⁅H,K⁆⁆

theorem conclude (h : Base.{u}) (G : Type u) [Group G] : Claim G := by
  refine ⟨obstruction,fun H K L N _ => modulo h H K L N, h, ?_, inside h, ?_⟩
  · intro H K L _ _ _
    have le := modulo h K L H (⁅⁅K,L⁆,H⁆ ⊔ ⁅⁅L,H⁆,K⁆) le_sup_left le_sup_right
    exact fun _ hx => mem_sup_of_normal_right.mp (le hx)
  · intro H K L
    exact ⟨congrArg (fun A : Subgroup G => ⁅A,L⁆) (commutator_comm H K),commutator_comm _ _⟩

end Arche.Lessons.Astra.NilpotentCommutatorCalculus1.Shared
