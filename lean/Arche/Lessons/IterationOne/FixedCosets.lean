import Mathlib
import Arche.Lessons.IterationOne.StabilizerSlip
namespace Arche.Lessons.IterationOne.FixedCosets
open StabilizerSlip MulAction
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
section General
variable {G : Type} [Group G] [Fintype G] (H : Subgroup G)
def double (g : G) : Set G := {x | ∃ h k : H, x = h.val * g * k.val}
def label (g : G) : Q H (G ⧸ H) := Quotient.mk _ (g : G ⧸ H)

omit [Fintype G] in
lemma correspondence (x g : G) : x ∈ double H g ↔ label H x = label H g := by
  constructor
  · rintro ⟨h,k,rfl⟩
    apply Quotient.sound
    refine ⟨h,?_⟩
    change ((h.val*g : G) : G ⧸ H) = ↑(h.val*g*k.val)
    rw [QuotientGroup.eq, inv_mul_cancel_left]
    exact k.property
  · intro e
    obtain ⟨h,he⟩ := Quotient.exact e
    change ((h.val*g : G) : G ⧸ H) = ↑x at he
    rw [QuotientGroup.eq] at he
    exact ⟨h,⟨_,he⟩,(mul_inv_cancel_left _ _).symm⟩

lemma sizes (two : N H (G ⧸ H) = 2) :
    Nat.card (double H 1) = Nat.card H ∧
    ∀ g ∉ H, Nat.card (double H g) = Nat.card G - Nat.card H := by
  classical
  have E : double H 1 = (H : Set G) := by
    ext x
    constructor
    · rintro ⟨h,k,rfl⟩
      exact H.mul_mem (H.mul_mem h.property H.one_mem) k.property
    · intro hx
      exact ⟨⟨x,hx⟩,1,by simp⟩
  rw [E]
  refine ⟨rfl,?_⟩
  intro g hg
  have test (x : G) : x ∈ H ↔ label H x = label H 1 := by
    rw [← correspondence,E]; rfl
  have ne := mt (test g).mpr hg
  let _ := Fintype.ofFinite (Q H (G ⧸ H))
  have U : ({label H 1,label H g} : Finset _) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair (Ne.symm ne)]
    simpa [N,Nat.card_eq_fintype_card] using two.symm
  have D : double H g = (H : Set G)ᶜ := by
    ext x
    have m := Finset.mem_univ (label H x)
    rw [← U,Finset.mem_insert,Finset.mem_singleton] at m
    rw [correspondence,Set.mem_compl_iff,SetLike.mem_coe,test]
    grind
  rw [D,Nat.card_eq_fintype_card,Fintype.card_compl_set, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  simp only [← Nat.card_eq_fintype_card]
  rfl

variable [DecidablePred (· ∈ H)]
def fixedCount (p : Fin 3 → G) (h : H) :=
  (Finset.univ.filter fun i => (p i)⁻¹*h.val*p i ∈ H).card

lemma burn (p : Fin 3 → G) (idx : Nat.card G = 3 * Nat.card H)
    (distinct : ∀ i j, (p i)⁻¹*p j ∈ H → i = j)
    (s : ∑ h : H, fixedCount H p h = 2 * Fintype.card H) :
    N H (G ⧸ H) = 2 := by
  classical
  have card : Nat.card (G ⧸ H) = 3 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (H.card_eq_card_quotient_mul_card_subgroup.symm.trans idx)
  let e : Fin 3 ≃ G ⧸ H := Equiv.ofBijective (fun i => (p i : G ⧸ H))
    ((Nat.bijective_iff_injective_and_card _).mpr
      ⟨fun i j h => distinct i j (QuotientGroup.eq.mp h),by rw [card,Nat.card_fin]⟩)
  have F (h : H) : f H (G ⧸ H) h = fixedCount H p h := by
    unfold f fixedCount
    rw [← Fintype.card_subtype,← Nat.card_eq_fintype_card]
    symm
    apply Nat.card_congr
    apply Equiv.subtypeEquiv e
    intro i
    rw [mem_fixedBy,eq_comm (a := h • e i)]
    change _ ↔ (p i : G ⧸ H) = ↑(h.val*p i)
    rw [QuotientGroup.eq,mul_assoc]
  have a := average H (G ⧸ H)
  simp_rw [F] at a
  exact Nat.eq_of_mul_eq_mul_right Fintype.card_pos (a.symm.trans s)
end General

abbrev S := Equiv.Perm (Fin 3)
abbrev T := Equiv.Perm (Fin 4)
open Equiv
def hs : Finset S := {1,swap 0 1}
def ds : Finset T := {1,swap 0 1,swap 2 3,swap 0 1 * swap 2 3,
  swap 0 2 * swap 1 3,swap 0 3 * swap 1 2,
  swap 0 1 * (swap 0 2 * swap 1 3),swap 0 1 * (swap 0 3 * swap 1 2)}
def V : Finset T := {1,swap 0 1 * swap 2 3,swap 0 2 * swap 1 3,swap 0 3 * swap 1 2}
def H : Subgroup S where
  carrier := ↑hs
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide
def D : Subgroup T where
  carrier := ↑ds
  one_mem' := by decide
  mul_mem' := by decide
  inv_mem' := by decide
instance : DecidablePred (· ∈ H) := fun g => inferInstanceAs (Decidable (g ∈ hs))
instance : DecidablePred (· ∈ D) := fun g => inferInstanceAs (Decidable (g ∈ ds))
def p : Fin 3 → S := ![1,swap 0 2,swap 1 2]
def q : Fin 3 → T := ![1,swap 1 2,swap 1 3]

/-- x.grp.actions.orbit-counting.09.solution, part (a). -/
theorem three : N H (S ⧸ H) = 2 ∧ Nat.card (double H 1) = 2 ∧
    ∀ g ∉ H, Nat.card (double H g) = 4 := by
  have hc : Fintype.card H = 2 := by decide
  have sc : Nat.card S = 6 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  have a : ∀ h : H, fixedCount H p h = if h.val = 1 then 3 else 1 := by decide
  have sum : ∑ h : H, fixedCount H p h = 2 * Fintype.card H := by
    simp_rw [a]
    decide
  have n := burn H p (by rw [sc,Nat.card_eq_fintype_card,hc]) (by decide) sum
  have k := sizes H n
  rw [sc,Nat.card_eq_fintype_card (α := ↥H),hc] at k
  exact ⟨n,k⟩

/-- x.grp.actions.orbit-counting.09.solution, part (b). -/
theorem four : N D (T ⧸ D) = 2 ∧ Nat.card (double D 1) = 8 ∧
    (∀ g ∉ D, Nat.card (double D g) = 16) ∧
    ds.filter (fun h => (q 1)⁻¹*h*q 1 ∈ D) = V ∧ ds.card^2 / V.card = 16 := by
  have dc : Fintype.card D = 8 := by decide
  have tc : Nat.card T = 24 := by rw [Nat.card_eq_fintype_card,Fintype.card_perm]; decide
  have kernel : ∀ h : D, h.val ∈ V → ∀ i, (q i)⁻¹*h.val*q i ∈ V := by decide
  have other : ∀ h : D, h.val ∉ V → swap 0 1 * h.val ∈ V ∧
      ∀ i, (q i)⁻¹*h.val*q i ∈ D ↔ i = 0 := by decide
  have a : ∀ h : D, fixedCount D q h = if h.val ∈ V then 3 else 1 := by
    intro h
    unfold fixedCount
    split
    next hv =>
      have sub : ∀ v ∈ V, v ∈ D := by decide
      have all (i) := sub _ (kernel h hv i)
      simp [all]
    next hv => simp [(other h hv).2]; decide
  have sum : ∑ h : D, fixedCount D q h = 2 * Fintype.card D := by
    simp_rw [a]
    decide
  have n := burn D q (by rw [tc,Nat.card_eq_fintype_card,dc]) (by decide) sum
  have k := sizes D n
  rw [tc,Nat.card_eq_fintype_card (α := ↥D),dc] at k
  exact ⟨n,k.1,k.2,by decide,by decide⟩
end Arche.Lessons.IterationOne.FixedCosets
