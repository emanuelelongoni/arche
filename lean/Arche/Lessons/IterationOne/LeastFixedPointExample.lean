import Mathlib
import Arche.Lessons.IterationOne.StabilizerSlip
namespace Arche.Lessons.IterationOne.LeastFixedPointExample
open StabilizerSlip MulAction DihedralGroup
abbrev S := DihedralGroup 3
abbrev Y := ZMod 3 ⊕ Bool
-- r is (012), s negates the label. The two cosets are rotations and reflections.
def act : S → Y → Y
  | r j, .inl x => .inl (j+x)
  | sr j, .inl x => .inl (-(j+x))
  | r _, .inr b => .inr b
  | sr _, .inr b => .inr (!b)

instance exampleAction : MulAction S Y where
  smul := act
  one_smul := by decide
  mul_smul := by decide

lemma noCover {G : Type*} [Group G] (K L : Subgroup G)
    (a b : G) (ha : a ∉ L) (hb : b ∉ K) (cover : ∀ g, g ∈ K ∨ g ∈ L) : False := by
  have ak := (cover a).resolve_right ha
  have bl := (cover b).resolve_left hb
  rcases cover (a*b) with h|h
  · exact hb (by simpa using K.mul_mem (K.inv_mem ak) h)
  · exact ha (by simpa using L.mul_mem h (L.inv_mem bl))

/-- x.grp.actions.orbit-counting.14.solution -/
theorem least :
    (Nat.card Y = 5 ∧ (∀ y : Y, ∃ g : S, g • y ≠ y) ∧ (∀ g : S, ∃ y : Y, g • y = y)) ∧
    ∀ (G X : Type*) [Group G] [Finite G] [Finite X] [MulAction G X],
      (∀ y : X, ∃ g : G, g • y ≠ y) → (∀ g : G, ∃ y : X, g • y = y) → 5 ≤ Nat.card X := by
  refine ⟨by rw [Nat.card_eq_fintype_card]; decide,?_⟩
  intro G X _ _ _ _ moves fixes
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite X
  obtain ⟨x,_⟩ := fixes 1
  obtain ⟨b,hb⟩ := moves x
  have two : 1 < Nat.card X := by
    let _ : Nontrivial X := ⟨_,_,hb⟩
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have outside : ∃ z, z ∉ orbit G x := by
    by_contra! h
    have unique : ∀ q : Q G X, q = Quotient.mk (orbitRel G X) x := by
      intro q
      induction q using Quotient.inductionOn with
      | _ y => exact Quotient.sound (h y)
    have one : N G X = 1 := Nat.card_eq_one_iff_unique.mpr ⟨⟨fun i j => (unique i).trans (unique j).symm⟩,⟨Quotient.mk _ x⟩⟩
    have sum := average G X
    rw [one,one_mul] at sum
    have lt : (∑ _g : G, 1 : ℕ) < ∑ g : G, f G X g := by
      apply Finset.sum_lt_sum
      · intro g _
        obtain ⟨y,hy⟩ := fixes g
        let _ : Nonempty (fixedBy X g) := ⟨⟨y,hy⟩⟩
        exact Nat.card_pos
      · refine ⟨1,Finset.mem_univ _,?_⟩
        unfold f
        rw [show fixedBy X (1 : G) = Set.univ by ext; simp]
        simpa using two
    simp [sum] at lt
  obtain ⟨z,hz⟩ := outside
  obtain ⟨a,ha⟩ := moves z
  have sep (g h : G) : g • x ≠ h • z := by
    intro e
    exact hz ⟨h⁻¹*g, by dsimp; rw [mul_smul,e,inv_smul_smul]⟩
  have xz : x ≠ z := by simpa using sep 1 1
  have yz : b • x ≠ z := by simpa using sep b 1
  have xw : x ≠ a • z := by simpa using sep 1 a
  have yw := sep b a
  let B : Finset X := {x,b • x,z,a • z}
  have four : B.card = 4 := by
    simp [B,hb.symm,xz,xw,yz,yw,ha.symm]
  by_contra! small
  rw [Nat.card_eq_fintype_card] at small
  have all : B = Finset.univ := Finset.eq_univ_of_card _ (by
    have := Finset.card_le_univ B
    omega)
  have cases' (u : X) : u = x ∨ u = b • x ∨ u = z ∨ u = a • z := by
    have : u ∈ B := all.symm ▸ Finset.mem_univ u
    simpa [B] using this
  apply noCover (stabilizer G x) (stabilizer G z) a b ha hb
  intro g
  obtain ⟨u,hu⟩ := fixes g
  have gx : g • x = x ∨ g • x = b • x := by
    have n : g • x ≠ z := by simpa using sep g 1
    exact (cases' _).imp_right fun h => h.resolve_right (not_or.mpr ⟨n,sep g a⟩)
  have gz : g • z = z ∨ g • z = a • z := by
    have n : x ≠ g • z := by simpa using sep 1 g
    exact ((cases' _).resolve_left (Ne.symm n)).resolve_left (Ne.symm (sep b g))
  rcases cases' u with rfl|rfl|rfl|rfl
  · exact .inl hu
  · exact .inl (gx.resolve_right fun h => hb (smul_left_cancel g (hu.trans h.symm)))
  · exact .inr hu
  · exact .inr (gz.resolve_right fun h => ha (smul_left_cancel g (hu.trans h.symm)))
end Arche.Lessons.IterationOne.LeastFixedPointExample
