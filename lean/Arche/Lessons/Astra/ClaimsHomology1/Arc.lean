import Arche.Lessons.Astra.ClaimsHomology1.Shared
import Arche.Lessons.Astra.ClaimsHomology1.Point

namespace Arche.Lessons.Astra.ClaimsHomology1.Arc

open Arche.Lessons.Singular
open Pairs Chains Subdivision Arche.Lessons.Singular.Small Shared
noncomputable section
variable {R : Type} [CommRing R]


open Set unitInterval

def carrier {k : ℕ} (c : Chain R Space3 k) : Set Space3 :=
  ⋃ τ ∈ c.support, Set.range τ

lemma compact_carrier {k : ℕ} (c : Chain R Space3 k) : IsCompact (carrier c) :=
  c.support.finite_toSet.isCompact_biUnion (fun τ _ => isCompact_range τ.continuous)

lemma carrier_le {k : ℕ} {c : Chain R Space3 k} {S : Set Space3} :
    c ∈ region R S k ↔ carrier c ⊆ S := by
  change c ∈ Finsupp.supported R R {τ : C(Δ k,Space3) | ∀ t, τ t ∈ S} ↔ _
  rw [Finsupp.mem_supported]
  constructor
  · intro h x hx
    obtain ⟨τ,hτ,t,rfl⟩ := mem_iUnion₂.mp hx
    exact h hτ t
  · exact fun h τ hs t => h (mem_iUnion₂.mpr ⟨τ,hs,t,rfl⟩)

theorem joinAt {A B : Set Space3} (ha : IsCompact A) (hb : IsCompact B)
    {p : Space3} (e : A ∩ B = {p}) {z : Chain R Space3 2}
    (fa : Fills Aᶜ z) (fb : Fills Bᶜ z) : Fills (A ∪ B)ᶜ z := by
  obtain ⟨a,ha',da⟩ := fa
  obtain ⟨b,hb',db⟩ := fb
  have h : a-b ∈ region R {p}ᶜ 3 := by
    rw [← e]
    exact Submodule.sub_mem _ (within_mono (compl_subset_compl.mpr inter_subset_left) _ ha')
      (within_mono (compl_subset_compl.mpr inter_subset_right) _ hb')
  obtain ⟨w,hw,_,hf⟩ := Point.move p hb.isBounded h (by rw [map_sub,da,db,sub_self])
  rw [compl_union]
  apply glue ha.isClosed.isOpen_compl hb.isClosed.isOpen_compl ha'
    (Submodule.add_mem (region R Bᶜ 3) hb' hw) da
  rwa [← compl_inter,e,← sub_sub]

theorem outside (f : C(I,Space3)) (hinj : Function.Injective f)
    {z : Chain R Space3 2} (hz : z ∈ region R (range f)ᶜ 2)
    (cycle : bd R Space3 1 z = 0) : Fills (range f)ᶜ z := by
  have localFill (t : I) : Fills {f t}ᶜ z :=
    Point.fill _ (within_mono (compl_subset_compl.mpr (singleton_subset_iff.mpr
      (mem_range_self t))) _ hz) cycle
  choose a ha da using fun t => localFill t
  let U (t : I) := f ⁻¹' (carrier (a t))ᶜ
  have covers : univ ⊆ ⋃ t, U t := fun t _ => mem_iUnion.mpr
    ⟨t,fun h => carrier_le.mp (ha t) h rfl⟩
  obtain ⟨s,s0,mono,⟨m,hm⟩,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := U)
      (fun t => (compact_carrier _).isClosed.isOpen_compl.preimage f.continuous) covers
  have step (i : ℕ) : Fills (f '' Icc 0 (s i))ᶜ z := by
    induction i with
    | zero => rw [s0,Icc_self,image_singleton]; exact localFill 0
    | succ i ih =>
      have h : s i ≤ s (i+1) := mono (Nat.le_succ _)
      rw [← Icc_union_Icc_eq_Icc (show (0:I) ≤ s i from bot_le) h, image_union]
      refine joinAt (isCompact_Icc.image f.continuous) (isCompact_Icc.image f.continuous)
        (p := f (s i)) ?_ ih ?_
      · rw [← image_inter hinj]
        have eq : Icc 0 (s i) ∩ Icc (s i) (s (i+1)) = {s i} := by
          ext x
          exact ⟨fun h => le_antisymm h.1.2 h.2.1,by rintro rfl; exact ⟨⟨bot_le,le_rfl⟩,le_rfl,h⟩⟩
        rw [eq,image_singleton]
      · obtain ⟨t,ht⟩ := small i
        refine ⟨a t, carrier_le.mpr ?_, da t⟩
        rintro _ hx ⟨x,hx',rfl⟩
        exact ht hx' hx
  have e : Icc (0:I) 1 = univ := eq_univ_of_forall fun _ => ⟨bot_le,le_top⟩
  simpa only [hm m le_rfl,e,image_univ] using step m

theorem certificate (f : C(I,Space3)) (hinj : Function.Injective f)
    {z : Chain R Space3 2} (hz : z ∈ region R (range f)ᶜ 2)
    (cycle : bd R Space3 1 z = 0) (flat : Flat z) : FlatFills (range f)ᶜ z :=
  affine (isCompact_range f.continuous).isClosed.isOpen_compl flat (outside f hinj hz cycle)

end
end Arche.Lessons.Astra.ClaimsHomology1.Arc
