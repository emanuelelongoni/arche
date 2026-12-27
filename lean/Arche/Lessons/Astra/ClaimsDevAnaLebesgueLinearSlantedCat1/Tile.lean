import Mathlib

open Set MeasureTheory

namespace Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Tile

abbrev Plane := ℝ × ℝ

/-- The translates by -v, v ∈ L, cover the plane exactly once. -/
def Tiles (L : AddSubgroup Plane) (E : Set Plane) :=
  ∀ x : Plane, ∃! v : L, (v : Plane) + x ∈ E

theorem area (L : AddSubgroup Plane) [Countable L] (E E' : Set Plane)
    (m : MeasurableSet E) (m' : MeasurableSet E') (t : Tiles L E) (t' : Tiles L E') :
    volume E = volume E' := by
  have h : IsAddFundamentalDomain L E volume :=
    IsAddFundamentalDomain.mk' m.nullMeasurableSet t
  have h' : IsAddFundamentalDomain L E' volume :=
    IsAddFundamentalDomain.mk' m'.nullMeasurableSet t'
  exact h.measure_eq h'

abbrev Z := ℤ × ℤ
def lattice := AddSubgroup.closure ({(3,1),(1,2)} : Set Z)

def label : Z →+ ZMod 5 where
  toFun v := ((v.1 + 2*v.2 : ℤ) : ZMod 5)
  map_zero' := by simp
  map_add' := by intro x y; simp; ring

lemma ker : lattice = label.ker := by
  apply le_antisymm
  · apply (AddSubgroup.closure_le _).mpr
    rintro v (rfl|h)
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker]
      decide
    · rw [Set.mem_singleton_iff] at h
      subst v
      rw [SetLike.mem_coe,AddMonoidHom.mem_ker]
      decide
  · rintro ⟨x,y⟩ h
    change ((x + 2*y : ℤ) : ZMod 5) = 0 at h
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have a : ((3,1) : Z) ∈ lattice := AddSubgroup.subset_closure (by simp)
    have b : ((1,2) : Z) ∈ lattice := AddSubgroup.subset_closure (by simp)
    have eq : ((x,y) : Z) = (2*k-y) • ((3,1) : Z) + (y-k) • ((1,2) : Z) := by
      norm_num at hk
      ext <;> simp <;> linarith
    rw [eq]
    exact lattice.add_mem (lattice.zsmul_mem a _) (lattice.zsmul_mem b _)

theorem five : Nat.card (Z ⧸ lattice) = 5 := by
  have onto : Function.Surjective label := by
    intro z
    refine ⟨((z.val:ℤ),0),?_⟩
    simp [label]
  rw [ker,Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective label onto).toEquiv,
    Nat.card_eq_fintype_card,ZMod.card]

theorem certificate : (type_of% area) ∧ Nat.card (Z ⧸ lattice) = 5 := ⟨area,five⟩

end Arche.Lessons.Astra.ClaimsDevAnaLebesgueLinearSlantedCat1.Tile
