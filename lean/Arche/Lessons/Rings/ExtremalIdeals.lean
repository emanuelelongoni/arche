import Mathlib
import Arche.Lessons.Rings.IdealChains

namespace Arche.ExtremalIdeals
open IdealChains TwoSidedIdeal
variable {R : Type*} [Ring R]

theorem minimal : DCC R ↔ ∀ F : Set (TwoSidedIdeal R), F.Nonempty →
    ∃ I ∈ F, ∀ J ∈ F, J ≤ I → J = I := by
  constructor
  · rintro h F ⟨I,hi⟩
    by_contra none
    have step (a : F) : ∃ b : F, b.val < a.val := by
      by_contra blocked
      apply none
      refine ⟨a.val,a.property,fun J hJ hle => ?_⟩
      by_contra ne
      exact blocked ⟨⟨J,hJ⟩,lt_of_le_of_ne hle ne⟩
    choose reply smaller using step
    let play : ℕ → F := Nat.rec ⟨I,hi⟩ (fun _ a => reply a)
    have strict : StrictAnti (fun n => (play n).val) :=
      strictAnti_nat_of_succ_lt fun n => smaller (play n)
    obtain ⟨n,stop⟩ := h _ strict.antitone
    exact (strict n.lt_succ_self).ne (stop _ n.le_succ)
  · intro hm c hc
    obtain ⟨_,⟨i,rfl⟩,lo⟩ := hm (Set.range c) ⟨c 0,0,rfl⟩
    exact ⟨i,fun j hij => lo (c j) ⟨j,rfl⟩ (hc hij)⟩

theorem finiteIdeals [Finite (TwoSidedIdeal R)] : ACC R ∧ DCC R := by
  constructor
  · apply maximalCriterion.mpr
    intro F ne
    obtain ⟨I,hI,H⟩ := (Set.toFinite F).exists_maximal ne
    exact ⟨I,hI,fun J hJ h => le_antisymm (H hJ h) h⟩
  · apply minimal.mpr
    intro F ne
    obtain ⟨I,hI,H⟩ := (Set.toFinite F).exists_minimal ne
    exact ⟨I,hI,fun J hJ h => le_antisymm h (H hJ h)⟩

theorem finiteRing [Finite R] : ACC R ∧ DCC R := by
  let _ : Finite (TwoSidedIdeal R) := Finite.of_injective
    (fun I : TwoSidedIdeal R => (I : Set R)) SetLike.coe_injective
  exact finiteIdeals

theorem field (K : Type*) [Field K] : ACC K ∧ DCC K := by
  classical
  have two (I : TwoSidedIdeal K) : I = ⊥ ∨ I = ⊤ := by
    by_cases h : I = ⊥
    · exact .inl h
    right
    obtain ⟨x,hx,hx0⟩ : ∃ x : K, x ∈ I ∧ x ≠ 0 := by
      by_contra! no
      exact h (bot_unique fun x hx => by simp [no x hx])
    have one : (1:K) ∈ I := by simpa [hx0] using I.mul_mem_left x⁻¹ x hx
    exact top_unique fun y _ => by simpa using I.mul_mem_left y 1 one
  let _ : Finite (TwoSidedIdeal K) := Finite.of_surjective
    (fun b : Bool => if b then (⊤ : TwoSidedIdeal K) else ⊥) (by
      intro I
      rcases two I with h|h
      · exact ⟨false,h.symm⟩
      · exact ⟨true,h.symm⟩)
  exact finiteIdeals

def vanish (S : Set ℝ) : TwoSidedIdeal C(ℝ,ℝ) :=
  mk' {f | ∀ x ∈ S, f x = 0}
    (by intro x _; rfl)
    (fun {f g} hf hg x hx => by simp [hf x hx,hg x hx])
    (fun {f} hf x hx => by simp [hf x hx])
    (fun {f g} hg x hx => by simp [hg x hx])
    (fun {f g} hf x hx => by simp [hf x hx])

theorem member (f : C(ℝ,ℝ)) (S : Set ℝ) : f ∈ vanish S ↔ ∀ x ∈ S, f x = 0 :=
  mem_mk' _ _ _ _ _ _ _

def up (n : ℕ) := vanish (Set.Ici (n : ℝ))
def down (n : ℕ) := vanish (Set.Iic (n : ℝ))

theorem functions : StrictMono up ∧ StrictAnti down ∧ ¬ ACC C(ℝ,ℝ) ∧ ¬ DCC C(ℝ,ℝ) := by
  have grow : StrictMono up := by
    intro i j ij
    have h : (i:ℝ) < j := by exact_mod_cast ij
    apply lt_of_le_not_ge
    · exact fun f hf => (member f _).mpr fun x hx => (member f _).mp hf x (h.le.trans hx)
    intro le
    let f : C(ℝ,ℝ) := ⟨fun x => max ((j:ℝ)-x) 0,by fun_prop⟩
    have m : f ∈ up j := (member f _).mpr fun x hx => max_eq_right (sub_nonpos.mpr hx)
    have e : max ((j:ℝ)-i) 0 = 0 := (member f _).mp (le m) i (by simp)
    exact (sub_pos.mpr h).not_ge ((le_max_left _ _).trans e.le)
  have shrink : StrictAnti down := by
    intro i j ij
    have h : (i:ℝ) < j := by exact_mod_cast ij
    apply lt_of_le_not_ge
    · exact fun f hf => (member f _).mpr fun x hx => (member f _).mp hf x (hx.trans h.le)
    intro le
    let f : C(ℝ,ℝ) := ⟨fun x => max (x-(i:ℝ)) 0,by fun_prop⟩
    have m : f ∈ down i := (member f _).mpr fun x hx => max_eq_right (sub_nonpos.mpr hx)
    have e : max ((j:ℝ)-i) 0 = 0 := (member f _).mp (le m) j (by simp)
    exact (sub_pos.mpr h).not_ge ((le_max_left _ _).trans e.le)
  refine ⟨grow,shrink,fun h => ?_,fun h => ?_⟩
  · obtain ⟨n,stop⟩ := h _ grow.monotone
    exact (grow n.lt_succ_self).ne' (stop _ n.le_succ)
  · obtain ⟨n,stop⟩ := h _ shrink.antitone
    exact (shrink n.lt_succ_self).ne (stop _ n.le_succ)

end Arche.ExtremalIdeals
