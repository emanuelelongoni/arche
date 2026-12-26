import Arche.Lessons.CertFour.PermSmall.Shared

namespace Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse
open Equiv Equiv.Perm Arche.Lessons.Permutations ClassSplitting
open Arche.Lessons.CertFour.PermSmall.Shared (DistinctOdd commutesWithOdd_iff)
variable {n : ℕ}

-- Swapping first with last, then proceeding inwards, reverses a word.
lemma backwards (l : List (Fin n)) (hl : l.Nodup) :
    ∃ r : Perm (Fin n), l.map r = l.reverse ∧ (∀ z, z ∉ l → r z = z) ∧
      sign r = (-1)^(l.length/2) := by
  induction l using WellFounded.induction (measure List.length).wf with
  | h l ih =>
    cases l with
    | nil => exact ⟨1,by simp⟩
    | cons a t =>
      cases t using List.reverseRecOn with
      | nil => exact ⟨1,by simp⟩
      | append_singleton m b =>
        obtain ⟨ha,h⟩ := List.nodup_cons.mp hl
        obtain ⟨hm,_,hd⟩ := List.nodup_append.mp h
        have h1 : a ∉ m := fun e => ha (List.mem_append_left _ e)
        have h2 : b ∉ m := fun e => hd b e b (by simp) rfl
        have hab : a ≠ b := fun e => ha (by simp [e])
        obtain ⟨s,hs,fix,sg⟩ := ih m (by change m.length < _; simp) hm
        refine ⟨swap a b * s,?_,?_,?_⟩
        · have e : m.map (swap a b * s) = m.reverse := by
            change m.map ((swap a b) ∘ s) = _
            rw [List.map_map.symm,hs]
            refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
            intro z hz
            rw [List.mem_reverse] at hz
            exact swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
          simp [fix a h1,fix b h2]; exact e
        · intro z hz
          simp only [List.mem_cons,List.mem_append,not_or] at hz
          rw [Perm.mul_apply,fix z hz.2.1,swap_apply_of_ne_of_ne hz.1 hz.2.2.1]
        · rw [map_mul,sign_swap hab,sg]
          rw [show (a :: (m ++ [b])).length / 2 = 1 + m.length / 2 by simp; omega,
            pow_add,pow_one]

def threes (m : Multiset ℕ) := m.countP (fun k => k % 4 = 3)

lemma one_cycle (σ : Perm (Fin n)) (h : σ.IsCycle) (ho : Odd σ.supportFinset.card) :
    ∃ r : Perm (Fin n), r.supportFinset ⊆ σ.supportFinset ∧
      σ⁻¹ = r * σ * r⁻¹ ∧ sign r = (-1)^threes σ.cycleType := by
  obtain ⟨x,hx⟩ := h.nonempty_supportFinset
  have ne := mem_supportFinset_iff.mp hx
  have len := length_toList σ x
  have p := formPerm_toList σ x
  rw [h.cycleOf_eq ne] at len p
  have hn := nodup_toList σ x
  cases e : σ.toList x with
  | nil => exact (toList_eq_nil_iff.mp e hx).elim
  | cons a l =>
    rw [e] at hn len p
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hn
    obtain ⟨r,hr,fix,sg⟩ := backwards l hl
    refine ⟨r,?_,?_,?_⟩
    · intro z hz
      have hz' : z ∈ σ.toList x := by
        rw [e]
        exact List.mem_cons_of_mem _ (by_contra fun he => mem_supportFinset_iff.mp hz (fix z he))
      exact mem_supportFinset_iff.mpr ((isCycle_iff_sameCycle ne).mp h
        |>.mp (mem_toList_iff.mp hz').1)
    · have rel : r * (a::l).formPerm * r⁻¹ = ((a::l).map r).formPerm :=
        Cycles.cyclesRelabelWordByEntries r _ hn
      rw [← p,rel,List.map_cons,fix a ha,hr,← List.formPerm_reverse,List.reverse_cons]
      have hnd : (a :: l.reverse).Nodup := by simp [ha,hl]
      simpa using List.formPerm_rotate _ hnd 1
    · rw [sg,h.cycleType]
      simp only [List.length_cons] at len
      obtain ⟨k,hk⟩ := ho
      unfold threes
      rw [show ({σ.supportFinset.card} : Multiset ℕ) = σ.supportFinset.card ::ₘ 0 from rfl,
        Multiset.countP_cons,Multiset.countP_zero,zero_add]
      split
      · rw [pow_one]
        exact (show Odd (l.length / 2) from ⟨l.length/4,by omega⟩).neg_one_pow
      · rw [pow_zero]
        exact (show Even (l.length / 2) from ⟨l.length/4,by omega⟩).neg_one_pow

lemma reverser (σ : Perm (Fin n)) (ho : ∀ k ∈ σ.cycleType, Odd k) :
    ∃ r : Perm (Fin n), r.supportFinset ⊆ σ.supportFinset ∧
      σ⁻¹ = r * σ * r⁻¹ ∧ sign r = (-1)^threes σ.cycleType := by
  induction σ using cycle_induction_on with
  | base_one => exact ⟨1,by simp [threes]⟩
  | base_cycles σ hc => exact one_cycle σ hc (ho _ (by rw [hc.cycleType]; simp))
  | induction_disjoint σ τ hd _ hσ hτ =>
    rw [hd.cycleType_mul] at ho
    obtain ⟨r,hr,er,sr⟩ := hσ (fun k hk => ho k (Multiset.mem_add.mpr (.inl hk)))
    obtain ⟨s,hs,es,ss⟩ := hτ (fun k hk => ho k (Multiset.mem_add.mpr (.inr hk)))
    have hd' := disjoint_iff_disjoint_supportFinset.mp hd
    have rs : r.Disjoint s := disjoint_iff_disjoint_supportFinset.mpr (hd'.mono hr hs)
    have rt : r.Disjoint τ := disjoint_iff_disjoint_supportFinset.mpr (hd'.mono_left hr)
    have su : s.Disjoint σ := disjoint_iff_disjoint_supportFinset.mpr (hd'.symm.mono_left hs)
    refine ⟨r*s,?_,?_,?_⟩
    · rw [rs.supportFinset_mul,hd.supportFinset_mul]
      exact Finset.union_subset_union hr hs
    · have e1 : r*s*σ*(r*s)⁻¹ = σ⁻¹ := by
        rw [er,mul_inv_rev,mul_assoc r s σ,su.commute.eq]; group
      have e2 : r*s*τ*(r*s)⁻¹ = τ⁻¹ := by
        rw [es,rs.commute.eq,mul_inv_rev,mul_assoc s r τ,rt.commute.eq]; group
      rw [mul_inv_rev,hd.symm.inv_left.inv_right.commute.eq,← e1,← e2]
      group
    · rw [map_mul,sr,ss,hd.cycleType_mul]
      simp only [threes,Multiset.countP_add,pow_add]

lemma even_iff (x : alternatingGroup (Fin n)) :
    IsConj x x⁻¹ ↔ EvenlyConj x.val x.val⁻¹ := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.val,mem_alternatingGroup.mp g.property,congrArg Subtype.val hg.symm⟩
  · rintro ⟨g,hg,e⟩
    exact ⟨⟨g,mem_alternatingGroup.mpr hg⟩,Subtype.ext e.symm⟩

lemma criterion (x : alternatingGroup (Fin n)) :
    (¬ DistinctOdd n x.val.cycleType → IsConj x x⁻¹) ∧
    (DistinctOdd n x.val.cycleType → (IsConj x x⁻¹ ↔ Even (threes x.val.cycleType))) := by
  rw [even_iff]
  constructor
  · intro hn
    rw [← inClass,← repair x ((commutesWithOdd_iff x.val).mpr hn)]
    obtain ⟨g,hg⟩ := isConj_iff.mp
      (isConj_iff_cycleType_eq.mpr (cycleType_inv x.val).symm)
    exact ⟨g,hg.symm⟩
  · intro hd
    obtain ⟨r,_,e,s⟩ := reverser x.val hd.1
    have no : ¬ CommutesWithOdd x.val := by rw [commutesWithOdd_iff]; exact not_not.mpr hd
    rw [← neg_one_pow_eq_one_iff_even (R:=ℤˣ) signsDiffer.symm,← s]
    constructor
    · rintro ⟨g,hg,he⟩
      exact ((cosetSigns _ _ _ e).2 no g he).symm.trans hg
    · intro hr; exact ⟨r,hr,e⟩

theorem certificate :
    (∀ n : ℕ, 2 ≤ n → ∀ x : alternatingGroup (Fin n),
      (¬ DistinctOdd n x.val.cycleType → IsConj x x⁻¹) ∧
      (DistinctOdd n x.val.cycleType → (IsConj x x⁻¹ ↔ Even (threes x.val.cycleType)))) ∧
    (∀ x : alternatingGroup (Fin 4), x.val.cycleType = {3} → ¬ IsConj x x⁻¹) ∧
    (∀ x : alternatingGroup (Fin 7), x.val.cycleType = {7} → ¬ IsConj x x⁻¹) ∧
    (∀ x : alternatingGroup (Fin 5), x.val.cycleType = {5} → IsConj x x⁻¹) := by
  refine ⟨fun _ _ => criterion,?_,?_,?_⟩
  all_goals
    intro x h
    rw [(criterion x).2 (by rw [h]; decide +kernel),h]
    decide +kernel

end Arche.Lessons.Astra.PermutationsClassSplitting1.Inverse
