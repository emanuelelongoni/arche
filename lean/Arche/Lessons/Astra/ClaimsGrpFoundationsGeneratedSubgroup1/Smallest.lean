import Mathlib


namespace Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup1.Smallest

theorem each_in_the_other {G : Type*} [Group G] {S T : Set G}
    (s : S ⊆ Subgroup.closure T) (t : T ⊆ Subgroup.closure S) :
    Subgroup.closure S ≤ Subgroup.closure T ∧ Subgroup.closure T ≤ Subgroup.closure S ∧
    Subgroup.closure S = Subgroup.closure T := by
  have a := (Subgroup.closure_le _).mpr s
  have b := (Subgroup.closure_le _).mpr t
  exact ⟨a,b,le_antisymm a b⟩

open AddSubgroup
theorem common_generators :
    (6 : ℤ) ∈ AddSubgroup.closure {2} ∧ (6 : ℤ) ∈ AddSubgroup.closure {3} ∧
    ({2} : Set ℤ) ∩ {3} = ∅ ∧ AddSubgroup.closure (({2} : Set ℤ) ∩ {3}) = ⊥ ∧
    (6 : ℤ) ∉ AddSubgroup.closure (({2} : Set ℤ) ∩ {3}) := by
  have e : ({2} : Set ℤ) ∩ {3} = ∅ := by ext x; simp
  rw [e,AddSubgroup.closure_empty]
  exact ⟨by rw [← zmultiples_eq_closure,Int.mem_zmultiples_iff]; decide,
    by rw [← zmultiples_eq_closure,Int.mem_zmultiples_iff]; decide,rfl,rfl,by simp⟩

def family : Set (AddSubgroup ℤ) := {H | ∃ x ∈ H, x ≠ (0 : ℤ)}

lemma omitPoint (n : ℤ) (hn : n ≠ 0) :
    zmultiples (2 * |n|) ∈ family ∧ n ∉ zmultiples (2 * |n|) := by
  have pos := abs_pos.mpr hn
  refine ⟨⟨_,mem_zmultiples _,by omega⟩,?_⟩
  rw [Int.mem_zmultiples_iff]
  intro d
  have da : 2 * |n| ∣ |n| := by
    rcases abs_choice n with h|h
    · exact dvd_trans d (dvd_of_eq h.symm)
    · exact dvd_trans d (by rw [h]; simp)
  have h := Int.le_of_dvd pos da
  omega

theorem smallest_with_two :
    (⊤ : AddSubgroup ℤ) ∈ family ∧
    (∀ n : ℤ, n ∈ sInf family ↔ ∀ H ∈ family, n ∈ H) ∧
    (∀ H ∈ family, sInf family ≤ H) ∧
    (∀ n : ℤ, n ≠ 0 → zmultiples (2 * |n|) ∈ family ∧ n ∉ zmultiples (2 * |n|)) ∧
    sInf family = ⊥ ∧ sInf family ∉ family ∧ (¬ ∃ H, IsLeast family H) ∧
    (∀ (S : Set ℤ) (F : Set (AddSubgroup ℤ)), (∀ H ∈ F, S ⊆ H) → S ⊆ (↑(sInf F : AddSubgroup ℤ) : Set ℤ)) := by
  have e : sInf family = ⊥ := by
    apply bot_unique
    intro x hx
    apply mem_bot.mpr
    by_contra h
    obtain ⟨yes,no⟩ := omitPoint x h
    exact no (sInf_le yes hx)
  have miss : sInf family ∉ family := by
    rintro ⟨x,hx,ne⟩
    rw [e,mem_bot] at hx
    exact ne hx
  refine ⟨⟨1,mem_top _,one_ne_zero⟩,fun _ => mem_sInf,fun _ h => sInf_le h,
    omitPoint,e,miss,?_,fun S F h x hx => mem_sInf.mpr fun H hH => h H hH hx⟩
  rintro ⟨H,h⟩
  have eq : H = sInf family := le_antisymm (le_sInf h.2) (sInf_le h.1)
  exact miss (eq ▸ h.1)

end Arche.Lessons.Astra.ClaimsGrpFoundationsGeneratedSubgroup1.Smallest
