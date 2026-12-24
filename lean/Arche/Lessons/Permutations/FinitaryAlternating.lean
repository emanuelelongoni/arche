import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

open Equiv Equiv.Perm Subgroup
namespace Arche.Lessons.Permutations.FinitaryAlternating
variable {X : Type*} [DecidableEq X]

/-- The even permutations of a finite subset, extended by the identity. -/
def stage (s : Finset X) : Subgroup (Perm X) :=
  (alternatingGroup s).map (Perm.ofSubtype : Perm s →* Perm X)

theorem stage_mono {s t : Finset X} (hst : s ⊆ t) : stage s ≤ stage t := by
  classical
  unfold stage
  rw [← closure_three_cycles_eq_alternating, MonoidHom.map_closure, Subgroup.closure_le]
  rintro _ ⟨g, hg, rfl⟩
  have hc : g.IsThreeCycle := hg
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < g.supportFinset.card by rw [hc.card_supportFinset]; decide)
  let i : s → t := fun z => ⟨z.val, hst z.property⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun z : t => z.val) h)
  let b := g a
  let c := g b
  have hab : a ≠ b := Ne.symm (mem_supportFinset_iff.mp ha)
  have hbc : b ≠ c := fun h => hab (g.injective h)
  let u : Perm t := swap (i a) (i b) * swap (i b) (i c)
  refine ⟨u, ?_, ?_⟩
  · change u ∈ alternatingGroup t
    rw [mem_alternatingGroup]
    simp [u, sign_swap (hi.ne hab), sign_swap (hi.ne hbc)]
  · have hrepr := hc.eq_swap_mul_swap_iff_mem_supportFinset.mpr ha
    rw [hrepr]
    simp only [u, map_mul, ofSubtype_swap_eq]
    rfl

/-- A permutation belongs exactly when it is even on some finite carrier and fixes its complement. -/
def finitaryAlt (X : Type*) [DecidableEq X] : Subgroup (Perm X) := ⨆ s : Finset X, stage s

theorem mem_finitaryAlt {g : Perm X} : g ∈ finitaryAlt X ↔ ∃ s : Finset X, g ∈ stage s := by
  apply Subgroup.mem_iSup_of_directed
  intro s t
  exact ⟨s ∪ t, stage_mono Finset.subset_union_left, stage_mono Finset.subset_union_right⟩

def embed (s : Finset X) : alternatingGroup s →* finitaryAlt X :=
  (((Perm.ofSubtype : Perm s →* Perm X).comp (alternatingGroup s).subtype)).codRestrict _ (fun g =>
    mem_finitaryAlt.mpr ⟨s, g.val, g.property, rfl⟩)

theorem embed_injective (s : Finset X) : Function.Injective (embed s) := by
  intro a b h
  exact Subtype.ext (Perm.ofSubtype_injective (congrArg Subtype.val h))

theorem mem_stage_iff {s : Finset X} {g : finitaryAlt X} :
    g.val ∈ stage s ↔ ∃ a : alternatingGroup s, embed s a = g := by
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨⟨a,ha⟩, Subtype.ext e⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a.val,a.property,rfl⟩


/-- A common finite carrier reduces a nontrivial normal subgroup to the finite theorem. -/
theorem simple_of_five (v : Finset X) (hv : 5 ≤ v.card) : IsSimpleGroup (finitaryAlt X) := by
  classical
  have vcard : 5 ≤ Nat.card v := by simpa using hv
  let : IsSimpleGroup (alternatingGroup v) := alternatingGroup.isSimpleGroup vcard
  obtain ⟨a,b,hab⟩ := exists_pair_ne (alternatingGroup v)
  refine { exists_pair_ne := ⟨embed v a, embed v b, (embed_injective v).ne hab⟩,
           eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  by_cases hn : N = ⊥
  · exact Or.inl hn
  right
  rw [Subgroup.eq_bot_iff_forall] at hn
  push Not at hn
  obtain ⟨x,hx,hx1⟩ := hn
  apply top_unique
  intro y _
  obtain ⟨s,hs⟩ := mem_finitaryAlt.mp x.property
  obtain ⟨t,ht⟩ := mem_finitaryAlt.mp y.property
  let u := s ∪ t ∪ v
  have su : s ⊆ u := fun _ hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have tu : t ⊆ u := fun _ hx => Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have vu : v ⊆ u := Finset.subset_union_right
  obtain ⟨a,ha⟩ := mem_stage_iff.mp (stage_mono su hs)
  obtain ⟨b,hb⟩ := mem_stage_iff.mp (stage_mono tu ht)
  -- Restrict the normal subgroup to the common finite carrier.
  let K := N.comap (embed u)
  have hc : 5 ≤ Nat.card u := by simpa using hv.trans (Finset.card_le_card vu)
  rcases alternatingGroup.normal_subgroup_eq_bot_or_eq_top hc (N := K) with h | h
  · have hak : a ∈ K := by change embed u a ∈ N; rwa [ha]
    rw [h, Subgroup.mem_bot] at hak
    exact (hx1 (ha.symm.trans (by simp [hak]))).elim
  · have hbk : b ∈ K := by simp [h]
    change embed u b ∈ N at hbk
    rwa [hb] at hbk

theorem infinite_finitaryAlt [Infinite X] : Infinite (finitaryAlt X) := by
  classical
  by_contra! h
  let : Finite (finitaryAlt X) := h
  -- A finite group cannot contain injective images of arbitrarily large finite stages.
  let m := Nat.card (finitaryAlt X) + 4
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq X (m+1)
  have cs : Nat.card s = m+1 := by simpa using hs
  have cs' : 1 < Nat.card s := by omega
  let : Nontrivial s := Finite.one_lt_card_iff_nontrivial.mp cs'
  have bound := Nat.card_le_card_of_injective (embed s) (embed_injective s)
  have size := two_mul_nat_card_alternatingGroup (α := s)
  rw [Nat.card_perm] at size
  rw [cs, Nat.factorial_succ] at size
  have hfac : 2 ≤ m.factorial := by
    have := Nat.factorial_le (show 2 ≤ m by dsimp [m]; omega)
    exact this
  have := Nat.mul_le_mul_left (m+1) hfac
  dsimp [m] at *
  omega

/-- The subgroup of all permutations even on a finite carrier, extended by the identity. -/
noncomputable def finitaryAlternating (α : Type*) : Subgroup (Perm α) := by
  classical
  exact finitaryAlt α

/-- On every infinite set the finitary alternating group is infinite and simple. -/
theorem infinite_and_simple (α : Type*) [Infinite α] :
    Infinite (finitaryAlternating α) ∧ IsSimpleGroup (finitaryAlternating α) := by
  classical
  obtain ⟨v,hv⟩ := Infinite.exists_subset_card_eq α 5
  exact ⟨infinite_finitaryAlt, simple_of_five v hv.ge⟩

end Arche.Lessons.Permutations.FinitaryAlternating
