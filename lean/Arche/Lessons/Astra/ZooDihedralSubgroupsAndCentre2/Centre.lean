import Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre1.Classes

namespace Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Centre
open ZooDihedralSubgroupsAndCentre1 DihedralGroup Subgroup

lemma singleton_class {G : Type*} [Group G] (x : G) :
    x ∈ center G ↔ (conjugatesOf x).ncard = 1 := by
  rw [mem_center_iff, Set.ncard_eq_one]
  constructor
  · intro h
    refine ⟨x, Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr mem_conjugatesOf_self)⟩
    intro y hy
    obtain ⟨g,rfl⟩ := isConj_iff.mp hy
    rw [h,mul_inv_cancel_right]
    exact rfl
  · rintro ⟨y,hy⟩ g
    have hx : x ∈ conjugatesOf x := mem_conjugatesOf_self
    have hg : g*x*g⁻¹ ∈ conjugatesOf x := isConj_iff.mpr ⟨g,rfl⟩
    rw [hy,Set.mem_singleton_iff] at hx hg
    exact mul_inv_eq_iff_eq_mul.mp (hg.trans hx.symm)

theorem certificate (n : ℕ) (hn : 3 ≤ n) :
    (∀ k : ℤ, r (k : ZMod n) ∈ center (DihedralGroup n) ↔ (n : ℤ) ∣ 2*k) ∧
    (∀ i : ZMod n, sr i ∉ center (DihedralGroup n)) ∧
    (Odd n → center (DihedralGroup n) = ⊥) ∧
    (Even n → (center (DihedralGroup n) : Set (DihedralGroup n)) =
      {1,(r 1)^(n/2)} ∧ (r (1 : ZMod n))^(n/2) ≠ 1) := by
  have : NeZero n := ⟨by omega⟩
  have sizes (x : DihedralGroup n) : x ∈ center (DihedralGroup n) ↔ Classes.size x = 1 := by
    rw [singleton_class, (Classes.conjugates_first.2.2.1 x).2.1]
  have rot (i : ZMod n) : r i ∈ center (DihedralGroup n) ↔ -i = i := by
    rw [sizes, Classes.size]
    split <;> simp_all
  have refl (i : ZMod n) : sr i ∉ center (DihedralGroup n) := by
    rw [sizes, Classes.size]
    split
    · rename_i he
      obtain ⟨m,hm⟩ := he
      omega
    · omega
  refine ⟨fun k => (rot _).trans (Classes.exponent_test k),refl,?_,?_⟩
  · intro ho
    ext x
    cases x with
    | r i => simp [-r_zero, rot, Shared.twice, Nat.not_even_iff_odd.mpr ho, one_def]
    | sr i => simp [-r_zero, refl, one_def]
  · intro he
    rw [r_one_pow,one_def]
    constructor
    · ext x
      cases x with
      | r i => simp [-r_zero, rot, Shared.twice, he]
      | sr i => simp [-r_zero, refl]
    · intro e
      have h := congrArg ZMod.val (r.inj e)
      rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at h
      omega

end Arche.Lessons.Astra.ZooDihedralSubgroupsAndCentre2.Centre
