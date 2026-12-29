import Arche.Lessons.SimplicialCohomology.Subdivision

namespace Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Identity

open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains
open Arche.Lessons.SimplicialCohomology.Shared
open Arche.Lessons.SimplicialCohomology.Subdivision

variable {V : Type} [Finite V] [LinearOrder V] {K : Complex V}

private lemma too_high {s : Finset V} {n : ℕ} {x : E ℤ V}
    (h : s.card < n) (hx : x ∈ C ℤ (simplex s) n) : x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l,hl,hs,rfl⟩ := hx
    apply word_zero
    intro hn
    have he : l.toFinset.card ≤ s.card := Finset.card_le_card hs
    rw [List.toFinset_card_of_nodup hn,hl] at he
    exact h.not_ge he
  | zero => rfl
  | add x y _ _ u v => rw [u,v,add_zero]
  | smul r x _ u => rw [u,smul_zero]

/-- A top-dimensional cycle in a face vanishes: coning it stays in the face
and raises dimension, so the resulting chain is zero. -/
private lemma top_cycle {s : Finset V} {n : ℕ} {x : E ℤ V}
    (h : s.card = n+1) (hx : x ∈ C ℤ (simplex s) (n+1)) (hd : d ℤ x = 0) : x = 0 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hj := join_mem ℤ (L := simplex s) a (fun _ ht _ => Finset.insert_subset ha ht) hx
  have hz := too_high (by omega) hj
  have he := d_join ℤ a x
  rw [hz, map_zero, hd, mul_zero, sub_zero] at he
  exact he.symm

private lemma rigid (φ : Cx.Hom (chains ℤ K) (chains ℤ K))
    (hv : ∀ v : V, ∀ h : [v].toFinset ∈ K.faces, φ.f 0 (sx ℤ [v] rfl h) = sx ℤ [v] rfl h)
    (hs : ∀ n (l : List V) (hl : l.length = n+1) (h : l.toFinset ∈ K.faces), l.Nodup →
      (φ.f n (sx ℤ l hl h)).val ∈ C ℤ (simplex l.toFinset) (n+1)) :
    ∀ n, φ.f n = LinearMap.id := by
  intro n
  induction n with
  | zero =>
    apply C_ext
    intro l hl h _
    obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp hl
    exact hv v h
  | succ n ih =>
    apply C_ext
    intro l hl h hn
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply top_cycle ((List.toFinset_card_of_nodup hn).trans hl)
    · refine Submodule.sub_mem _ (hs _ l hl h hn) ?_
      change word ℤ l ∈ C ℤ (simplex l.toFinset) (n+1+1)
      rw [← hl]
      exact gen ℤ (Finset.Subset.refl _)
    · rw [map_sub, ← bd_val, φ.comm, ih, LinearMap.id_apply, LinearMap.id_apply,
        bd_val, sub_self]

theorem m2 (φ : Cx.Hom (chains ℤ K) (chains ℤ K))
    (hv : ∀ v : V, ∀ h : [v].toFinset ∈ K.faces, φ.f 0 (sx ℤ [v] rfl h) = sx ℤ [v] rfl h)
    (hs : ∀ n (l : List V) (hl : l.length = n+1) (h : l.toFinset ∈ K.faces), l.Nodup →
      ∃ z : ℤ, φ.f n (sx ℤ l hl h) = z • sx ℤ l hl h) :
    ∀ n, φ.f n = LinearMap.id := by
  apply rigid φ hv
  intro n l hl h hn
  obtain ⟨z,hz⟩ := hs n l hl h hn
  rw [hz]
  change z • word ℤ l ∈ C ℤ (simplex l.toFinset) (n+1)
  rw [← hl]
  exact Submodule.smul_mem _ z (gen ℤ (Finset.Subset.refl _))

theorem m3 (K : Complex V) :
    ∀ n, ((pushHom last_map).comp (S ℤ K)).f n = LinearMap.id := by
  apply rigid
  · intro v hv
    apply Subtype.ext
    change push ℤ (last K) (cut ℤ K 0 (sx ℤ [v] rfl hv)) = word ℤ [v]
    rw [cut_vertex, ← word_one, Boundary.onWord, List.map_singleton]
    have he := last_mem (K := K) ⟨[v].toFinset, hv, by simp⟩
    have he' : last K ⟨[v].toFinset, hv, by simp⟩ = v :=
      List.mem_singleton.mp (List.mem_toFinset.mp he)
    rw [he']
  · intro n l hl h hn
    refine Boundary.preserves ℤ (K := inside K l.toFinset) (fun t ht => ?_)
      (cut_inside n l hl h hn)
    exact Finset.image_subset_iff.mpr fun a ha => ht.2 a ha (last_mem a)

end Arche.Lessons.Astra.ClaimsDevTopCohomologySubdivisionFinerNet1.Identity
