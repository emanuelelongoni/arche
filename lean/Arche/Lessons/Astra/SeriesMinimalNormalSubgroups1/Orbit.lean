import Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Find
import Arche.Lessons.Products.InternalDirectProduct
import Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

namespace Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Orbit
open Arche.Lessons.Products.InternalDirectProduct
open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.SimplePowers
open Arche.Lessons.GroupSeries.NormalSubgroupsOfSimpleProducts

variable {G A : Type*} [Group G] [Group A]
variable (ρ : A →* MulAut G) (S : Subgroup G)

def image (a : A) := S.map (ρ a).toMonoidHom

lemma initial : image ρ S 1 = S := by
  rw [image, map_one]
  exact Subgroup.map_id S

noncomputable def iso (a : A) : S ≃* image ρ S a :=
  S.equivMapOfInjective _ (ρ a).injective

def Good (n : ℕ) (f : ℕ → A) : Prop :=
  f 0 = 1 ∧ ∀ i < n, prefixJoin (image ρ S ∘ f) i ⊓ image ρ S (f i) = ⊥

variable {ρ S}

lemma size [Finite G] (hs : MinimalNormal S) {n : ℕ} {f : ℕ → A} (h : Good ρ S n f) :
    n ≤ Nat.card G := by
  have : Nontrivial S := (S.nontrivial_iff_ne_bot).mpr hs.2.1
  let H := image ρ S ∘ f
  obtain ⟨e, -⟩ := orderedPrefixIsoByInduction H
    (fun i => (Find.transport (ρ (f i)) hs).1) n h.2
  let u : (Fin n → S) ≃* prefixJoin H n :=
    (MulEquiv.piCongrRight fun i : Fin n => iso ρ S (f i.val)).trans e
  have le := Nat.card_le_card_of_injective (prefixJoin H n).subtype Subtype.val_injective
  rw [← Nat.card_congr u.toEquiv, Nat.card_fun, Nat.card_fin] at le
  exact Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_left (Finite.one_lt_card (α := S)) n).trans le)

lemma extend {n : ℕ} {f : ℕ → A} (h : Good ρ S (n+1) f) {a : A}
    (dis : prefixJoin (image ρ S ∘ f) (n+1) ⊓ image ρ S a = ⊥) :
    ∃ g, Good ρ S (n+2) g := by
  let g := Function.update f (n+1) a
  refine ⟨g, by simp [g,h.1], fun i hi => ?_⟩
  have same : prefixJoin (image ρ S ∘ g) i = prefixJoin (image ρ S ∘ f) i := by
    unfold prefixJoin
    exact iSup_congr fun j => by
      simp [g, Function.update_of_ne (show j.val ≠ n+1 by omega)]
  rw [same]
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
  · simpa [g, lt.ne] using h.2 i lt
  · simpa [g] using dis

lemma lift {K : Subgroup S} (hs : MinimalNormal S) (hn : (K.map S.subtype).Normal) :
    K = ⊥ ∨ K = ⊤ := by
  rcases hs.2.2 _ hn (fun _ ⟨x, _, e⟩ => e ▸ x.property) with h|h
  · left; apply Subgroup.map_injective S.subtype_injective; rw [h, Subgroup.map_bot]
  · right; apply Subgroup.map_injective S.subtype_injective; rw [h, Subgroup.map_top, Subgroup.range_subtype]

lemma simple_factor {n : ℕ} {T : Fin n → Subgroup G} (ht : IsInternalProduct T) (i : Fin n)
    (hs : MinimalNormal (T i)) : IsSimpleGroup (T i) := by
  let : Nontrivial (T i) := ((T i).nontrivial_iff_ne_bot).mpr hs.2.1
  refine { eq_bot_or_eq_top_of_normal := fun K hk => lift hs ⟨?_⟩ }
  rintro _ ⟨x, hx, rfl⟩ g
  exact ⟨_, hk.conj_mem x hx (coord ht i g), (conj_eq ht g x.property).symm⟩

theorem largest [Finite G] (ρ : A →* MulAut G) (S : Subgroup G) (hs : MinimalNormal S)
    (irr : ∀ P : Subgroup G, P ≠ ⊥ → (∀ a x, x ∈ P → ρ a x ∈ P) → P = ⊤) :
    IsSimpleGroup S ∧ ∃ k : ℕ, ∃ a : Fin (k+1) → A, a 0 = 1 ∧
      IsInternalProduct (fun i => image ρ S (a i)) ∧ Nonempty (G ≃* (Fin (k+1) → S)) := by
  classical
  let OK := fun k => ∃ f, Good ρ S (k+1) f
  have base : OK 0 := by
    refine ⟨fun _ => 1, rfl, fun i hi => ?_⟩
    simp [Nat.lt_one_iff.mp hi, prefixJoin]
  let k := Nat.findGreatest OK (Nat.card G)
  obtain ⟨f, good⟩ := Nat.findGreatest_spec (P := OK) (Nat.zero_le (Nat.card G)) base
  let H := image ρ S ∘ f
  have normal (i : ℕ) : (H i).Normal := (Find.transport (ρ (f i)) hs).1
  let P := prefixJoin H (k+1)
  have pn : P.Normal := by
    let : ∀ i : Fin (k+1), (H i.val).Normal := fun i => normal _
    unfold P prefixJoin
    infer_instance
  have all (a : A) : image ρ S a ≤ P := by
    have hm := Find.transport (ρ a) hs
    let : (image ρ S a).Normal := hm.1
    rcases hm.2.2 (P ⊓ image ρ S a) (by infer_instance) inf_le_right with dis|eq
    · obtain ⟨g, hg⟩ := extend good (a := a) dis
      exact False.elim (Nat.not_succ_le_self k
        (Nat.le_findGreatest (P := OK) ((Nat.le_succ _).trans (size hs hg)) ⟨g,hg⟩))
    · exact eq.ge.trans inf_le_left
  have full : P = ⊤ := by
    apply irr
    · have le := all 1
      rw [initial] at le
      exact fun h => hs.2.1 (eq_bot_iff.mpr (le.trans_eq h))
    · intro a
      change P ≤ P.comap (ρ a).toMonoidHom
      apply iSup_le
      rintro i _ ⟨x,hx,rfl⟩
      apply all (a * f i.val)
      exact ⟨x,hx, by rw [map_mul]; rfl⟩
  let T := fun i : Fin (k+1) => H i.val
  have indep := ((finiteFactorsRecognition H normal (k+1)).mpr
    (finiteFactorsFullEarlierMeetGivesRecognition H normal (k+1) full good.2)).1
  have ht : IsInternalProduct T := by
    refine ⟨fun i => normal _, iSupIndep_def.mpr fun i => ?_, full⟩
    have hi := indep i
    unfold othersJoin at hi
    rw [iSup_subtype] at hi
    exact disjoint_iff.mpr hi
  have start : T 0 = S := by simp [T,H,good.1,initial]
  have simple := simple_factor ht 0 (by rw [start]; exact hs)
  rw [start] at simple
  exact ⟨simple, k, fun i => f i.val, good.1, ht,
    ⟨(multiply ht).symm.trans (MulEquiv.piCongrRight fun i => (iso ρ S (f i.val)).symm)⟩⟩

theorem minimal_normal (N : Subgroup G) [Finite N] (hn : MinimalNormal N)
    (S : Subgroup N) (hs : MinimalNormal S) :
    let _ : N.Normal := hn.1
    IsSimpleGroup S ∧ ∃ k : ℕ, ∃ g : Fin (k+1) → G, g 0 = 1 ∧
      IsInternalProduct (fun i => image (MulAut.conjNormal (H := N)) S (g i)) ∧
        Nonempty (N ≃* (Fin (k+1) → S)) := by
  let : N.Normal := hn.1
  apply largest _ S hs
  intro P ne stable
  refine (lift hn (K := P) ⟨?_⟩).resolve_left ne
  rintro _ ⟨x,hx,rfl⟩ g
  exact ⟨_,stable g x hx, rfl⟩

theorem conjugates (N : Subgroup G) [Finite N] (hn : MinimalNormal N) :
    let _ : N.Normal := hn.1
    (∃ S : Subgroup N, MinimalNormal S ∧ IsSimpleGroup S ∧
      ∃ k : ℕ, Nonempty (N ≃* (Fin (k+1) → S))) ∧
    (∀ S : Subgroup N, MinimalNormal S → IsSimpleGroup S ∧
      ∃ k : ℕ, ∃ g : Fin (k+1) → G, g 0 = 1 ∧
        IsInternalProduct (fun i => image (MulAut.conjNormal (H := N)) S (g i)) ∧
          Nonempty (N ≃* (Fin (k+1) → S))) := by
  let : Nontrivial N := (N.nontrivial_iff_ne_bot).mpr hn.2.1
  obtain ⟨S,hs⟩ := Find.exists_minimal (G := N)
  obtain ⟨simple,k,_,_,_,e⟩ := minimal_normal N hn S hs
  exact ⟨⟨S,hs,simple,k,e⟩, minimal_normal N hn⟩

end Arche.Lessons.Astra.SeriesMinimalNormalSubgroups1.Orbit
