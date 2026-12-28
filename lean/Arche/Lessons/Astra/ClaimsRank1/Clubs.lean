import Arche.Lessons.CountingAlgebra.Clubs
import Arche.Lessons.CountingAlgebra.Lines

namespace Arche.Lessons.Astra.ClaimsRank1.Clubs
open Arche.Lessons.CountingAlgebra Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

theorem oddClubs (S : Finset (Finset V)) (ho : ∀ s ∈ S, Odd s.card)
    (he : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Even (s ∩ t).card) :
    S.card ≤ Fintype.card V := by
  simpa using Arche.Lessons.CountingAlgebra.Clubs.oddtown (fun i : S => i.val)
    (fun i => ho _ i.property) (fun i j h => he _ i.property _ j.property (mt Subtype.ext h))

theorem sameOverlap (S : Finset (Finset V)) (hn : 1 ≤ Fintype.card V)
    (k : ℕ) (hk : 1 ≤ k)
    (h : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (s ∩ t).card = k) :
    S.card ≤ Fintype.card V := by
  simpa using Fisher.fisher (fun i : S => i.val) hn Subtype.val_injective k hk
    (fun i j ne => h _ i.property _ j.property (mt Subtype.ext ne))

theorem evenClubs (hv : Fintype.card V = 32) :
    (∀ S : Finset (Finset V), (∀ s ∈ S, ∀ t ∈ S, Even (s ∩ t).card) → S.card ≤ 2^16) ∧
    ∃ S : Finset (Finset V), S.card = 2^16 ∧ ∀ s ∈ S, ∀ t ∈ S, Even (s ∩ t).card := by
  constructor
  · intro S h
    simpa [hv] using Arche.Lessons.CountingAlgebra.Clubs.eventown (fun i : S => i.val)
      Subtype.val_injective (fun i j => h _ i.property _ j.property)
  let e := (Fintype.equivOfCardEq (α := Fin 16 × Bool) (β := V) (by simp [hv])).toEmbedding
  let f (s : Finset (Fin 16)) := (s ×ˢ (univ : Finset Bool)).map e
  have inj : Function.Injective f := by
    intro s t h
    ext i
    simpa [f] using (show e (i,true) ∈ f s ↔ e (i,true) ∈ f t by rw [h])
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj]; simp,?_⟩
  intro s hs t ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  obtain ⟨b,_,rfl⟩ := mem_image.mp ht
  have eq : f a ∩ f b = f (a ∩ b) := by
    unfold f
    rw [← map_inter]
    congr 1
    ext x; simp
  rw [eq]
  simp [f]

open scoped Classical
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The affine lines spanned by distinct pairs, counting each line once. -/
def joins (S : Finset Plane) : Finset (AffineSubspace ℝ Plane) :=
  S.offDiag.image fun p => line[ℝ,p.1,p.2]

theorem pointsLines (S : Finset Plane) (h : ¬ Collinear ℝ (S : Set Plane)) :
    S.card ≤ (joins S).card := by
  let L := joins S
  let D := fun l : L => (univ : Finset S).filter fun p => p.val ∈ l.val
  have data (l : L) : ∃ a b : S, a ≠ b ∧ l.val = line[ℝ,a.val,b.val] := by
    obtain ⟨⟨a,b⟩,hp,e⟩ := mem_image.mp l.property
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hp
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,fun eq => ne (congrArg Subtype.val eq),e.symm⟩
  have proper (l : L) : ∃ p, p ∉ D l := by
    obtain ⟨a,b,_,e⟩ := data l
    by_contra! all
    apply h
    rw [collinear_iff_of_mem (k := ℝ) (show a.val ∈ (S : Set Plane) from a.property)]
    refine ⟨b.val -ᵥ a.val,fun p hp => ?_⟩
    have he : p ∈ l.val := (mem_filter.mp (all ⟨p,hp⟩)).2
    rw [e,← vsub_vadd p a.val,vadd_left_mem_affineSpan_pair] at he
    obtain ⟨r,hr⟩ := he
    exact ⟨r,by rw [hr,vsub_vadd]⟩
  have join (a b : S) (ne : a ≠ b) : ∃! l, a ∈ D l ∧ b ∈ D l := by
    have d := mt Subtype.ext ne
    let l : L := ⟨line[ℝ,a.val,b.val],mem_image.mpr
      ⟨(a.val,b.val),mem_offDiag.mpr ⟨a.property,b.property,d⟩,rfl⟩⟩
    refine ⟨l,⟨mem_filter.mpr ⟨mem_univ _,left_mem_affineSpan_pair _ _ _⟩,
      mem_filter.mpr ⟨mem_univ _,right_mem_affineSpan_pair _ _ _⟩⟩,?_⟩
    rintro k ⟨hk,hk'⟩
    have a' : a.val ∈ k.val := (mem_filter.mp hk).2
    have b' : b.val ∈ k.val := (mem_filter.mp hk').2
    obtain ⟨p,q,_,e⟩ := data k
    rw [e] at a' b'
    exact Subtype.ext (e.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne a' b' d).symm)
  have size (l : L) : 2 ≤ (D l).card := by
    obtain ⟨a,b,ne,e⟩ := data l
    exact one_lt_card.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,e.symm ▸ left_mem_affineSpan_pair _ _ _⟩,
      b,mem_filter.mpr ⟨mem_univ _,e.symm ▸ right_mem_affineSpan_pair _ _ _⟩,ne⟩
  have hn : 2 ≤ Fintype.card S := by
    rw [Fintype.card_coe]
    by_contra! small
    have sub := card_le_one.mp (show S.card ≤ 1 by omega)
    by_cases hs : S.Nonempty
    · obtain ⟨p,hp⟩ := hs
      exact h ((collinear_singleton ℝ p).subset (fun x hx => sub _ hx _ hp))
    rw [not_nonempty_iff_eq_empty.mp hs] at h
    exact h (by simpa using (collinear_empty ℝ (P := Plane)))
  simpa [L] using Lines.byFisher D hn proper join size

end
end Arche.Lessons.Astra.ClaimsRank1.Clubs
