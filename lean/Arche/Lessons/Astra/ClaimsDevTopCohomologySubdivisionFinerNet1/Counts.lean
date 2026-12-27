import Arche.Lessons.SimplicialCohomology.TorusHomology
import Arche.Lessons.SimplicialCohomology.Subdivision

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Counts
open Arche.Lessons.Simplicial.Chains Arche.Lessons.SimplicialCohomology
open TorusProducts TorusHomology Shared Subdivision Module
noncomputable section
open Classical
variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}
abbrev Allowed (K : Complex V) := Simp K → Prop
abbrev Choices (q : Allowed K) := {s : Simp K // q s}
abbrev Flags (q : Allowed K) (n : ℕ) :=
  {t : Finset (Simp K) // t ∈ (bary K).faces ∧ t.card = n ∧ ∀ a ∈ t, q a}
def below (q : Allowed K) (s : Simp K) : Allowed K := fun a => q a ∧ a.val ⊂ s.val
def allOf (K : Complex V) : Allowed K := fun _ => True

def glue {q : Allowed K} {n : ℕ}
    (z : Σ s : Choices q, Flags (below q s.val) n) : Flags q (n+1) := by
  obtain ⟨⟨s,hs⟩,⟨t,hf,hc,hq⟩⟩ := z
  have hn : s ∉ t := fun h => (hq s h).2.2 (Finset.Subset.refl _)
  refine ⟨insert s t,?_, by rw [Finset.card_insert_of_notMem hn,hc],?_⟩
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | ha <;>
      rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl (Finset.Subset.refl _)
    · exact Or.inr (hq b hb).2.1
    · rcases Finset.mem_insert.mp ha with h|h
      · left; rw [h]
      · exact Or.inl (hq a h).2.1
    · exact hf a ha b hb
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl|ha
    · exact hs
    · exact (hq a ha).1

lemma largest {q : Allowed K} {n : ℕ}
    (z : Σ s : Choices q, Flags (below q s.val) n) :
    large (glue z).val = z.1.val.val := by
  rcases z with ⟨⟨s,hs⟩,⟨t,hf,hc,hq⟩⟩
  change large (insert s t) = s.val
  apply Finset.Subset.antisymm _ (le_large (Finset.mem_insert_self _ _))
  apply Finset.biUnion_subset.mpr
  intro a ha
  rcases Finset.mem_insert.mp ha with rfl|ha
  · exact Finset.Subset.refl _
  · exact (hq a ha).2.1

lemma recurrence (q : Allowed K) (n : ℕ) [Fintype (Choices q)] :
    Nat.card (Flags q (n+1)) =
    ∑ s : Choices q, Nat.card (Flags (below q s.val) n) := by
  rw [← Nat.card_sigma]
  symm
  apply Nat.card_congr (Equiv.ofBijective (glue (q := q) (n := n)) _)
  constructor
  · rintro ⟨s,t⟩ ⟨a,b⟩ he
    have h := congrArg (fun w => large w.val) he
    rw [largest,largest] at h
    have sa : s = a := Subtype.ext (Subtype.ext h)
    subst a
    have h1 : insert s.val t.val = insert s.val b.val := congrArg Subtype.val he
    have nt : s.val ∉ t.val := fun h => (t.property.2.2 _ h).2.2 (Finset.Subset.refl _)
    have nb : s.val ∉ b.val := fun h => (b.property.2.2 _ h).2.2 (Finset.Subset.refl _)
    have tb : t = b := Subtype.ext (by
      simpa [Finset.erase_insert nt,Finset.erase_insert nb] using
        congrArg (fun w : Finset (Simp K) => w.erase s.val) h1)
    rw [tb]
  · rintro ⟨t,hf,hc,hq⟩
    obtain ⟨s,hs,he⟩ := large_mem hf (Finset.card_pos.mp (by omega))
    refine ⟨⟨⟨s,hq s hs⟩,⟨t.erase s,(bary K).down hf (Finset.erase_subset _ _),
      by rw [Finset.card_erase_of_mem hs,hc,Nat.add_sub_cancel],?_⟩⟩,
      Subtype.ext (Finset.insert_erase hs)⟩
    intro a ha
    obtain ⟨ne,ha⟩ := Finset.mem_erase.mp ha
    have sub : a.val ⊆ s.val := he.symm ▸ le_large ha
    exact ⟨hq a ha,sub,fun h => ne (Subtype.ext (Finset.Subset.antisymm sub h))⟩

def cnt (q : Allowed K) (j : ℕ) := Nat.card {s : Choices q // s.val.val.card = j}
def Down (q : Allowed K) := ∀ s, q s → ∀ a : Simp K, a.val ⊆ s.val → q a

lemma low_count (q : Allowed K) (dq : Down q) (s : Choices q) (j : ℕ) (hj : 0 < j) :
    cnt (below q s.val) j =
      if j < s.val.val.card then s.val.val.card.choose j else 0 := by
  unfold cnt
  split
  next h =>
    rw [← Finset.card_powersetCard,← Nat.card_coe_set_eq]
    let f := fun a : {a : Choices (below q s.val) // a.val.val.card = j} =>
      (⟨a.val.val.val,Finset.mem_powersetCard.mpr ⟨a.val.property.2.1,a.property⟩⟩ :
        ↥(s.val.val.powersetCard j))
    apply Nat.card_congr (Equiv.ofBijective f _)
    constructor
    · exact fun a b he => Subtype.ext (Subtype.ext (Subtype.ext (congrArg Subtype.val he)))
    · rintro ⟨t,ht⟩
      obtain ⟨sub,hc⟩ := Finset.mem_powersetCard.mp ht
      let a : Simp K := ⟨t,K.down s.val.property.1 sub, Finset.card_pos.mp (hc.symm ▸ hj)⟩
      exact ⟨⟨⟨a,dq _ s.property a sub, sub,fun e =>
        (not_le_of_gt h) (hc ▸ Finset.card_le_card e)⟩,hc⟩,rfl⟩
  next h =>
    apply Nat.card_eq_zero_of_isEmpty
    exact ⟨fun a => h (a.property ▸ Finset.card_lt_card a.val.property.2)⟩

def Small (K : Complex V) := ∀ s : Simp K, s.val.card ≤ 3

lemma sum_three (q : Allowed K) (sm : Small K) [Fintype (Choices q)] (f : Choices q → ℕ)
    (a b c : ℕ) (ha : ∀ i : Choices q, i.val.val.card = 1 → f i = a)
    (hb : ∀ i : Choices q, i.val.val.card = 2 → f i = b) (hc : ∀ i : Choices q, i.val.val.card = 3 → f i = c) :
    ∑ i, f i = cnt q 1 * a + cnt q 2 * b + cnt q 3 * c := by
  have eq (j k : ℕ) :
      cnt q j * k = ∑ i : Choices q, if i.val.val.card = j then k else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul,cnt,Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [eq,eq,eq,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have l := Finset.card_pos.mpr i.val.property.2
  have u := sm i.val
  have e : i.val.val.card = 1 ∨ i.val.val.card = 2 ∨ i.val.val.card = 3 := by omega
  rcases e with e|e|e <;> simp [e,ha i,hb i,hc i]

lemma one_flag (q : Allowed K) (sm : Small K) :
    Nat.card (Flags q 1) = cnt q 1 + cnt q 2 + cnt q 3 := by
  letI := Fintype.ofFinite (Choices q)
  have zero (r : Allowed K) : Nat.card (Flags r 0) = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨∅,(bary K).empty,rfl,by simp⟩,fun t => Subtype.ext (Finset.card_eq_zero.mp t.property.2.1)⟩
  rw [recurrence q 0]
  simp_rw [zero]
  simpa only [mul_one] using sum_three q sm (fun _ => 1) 1 1 1 (by simp) (by simp) (by simp)
