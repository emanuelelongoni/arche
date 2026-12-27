import Arche.Lessons.GroupSeries.Defs
import Arche.Lessons.GroupProofs.Cosets.DedekindByCosets
import Mathlib

namespace Arche.Lessons.Astra.SeriesChainConditions1.Closure

open Subgroup Arche.Lessons.GroupSeries.Defs
open Arche.Lessons.GroupProofs.Cosets.DedekindByCosets
variable {G D : Type*} [Group G] [Group D] {d : Bool}
  {P : Subgroup G → Prop} {Q : Subgroup D → Prop}

def along (d : Bool) (H : ℕ → Subgroup G) :=
  if d then Monotone H else Antitone H

def stable (d : Bool) (P : Subgroup G → Prop) :=
  ∀ H : ℕ → Subgroup G, (∀ i, P (H i)) → along d H → ∃ n, ∀ i ≥ n, H i = H n

lemma ascending : stable true P ↔ MaxOn G P := Iff.rfl
lemma descending : stable false P ↔ MinOn G P := Iff.rfl

lemma carry {H : ℕ → Subgroup G} (h : along d H)
    {f : Subgroup G → Subgroup D} (m : Monotone f) : along d (fun i => f (H i)) := by
  cases d
  · exact m.comp_antitone h
  · exact m.comp h

lemma pull (h : stable d Q) (f : Subgroup G → Subgroup D) (m : Monotone f)
    (pq : ∀ X, P X → Q (f X))
    (inj : ∀ X Y, P X → P Y → f X = f Y → X = Y) : stable d P := by
  intro H ph mh
  obtain ⟨n,hn⟩ := h _ (fun i => pq _ (ph i)) (carry mh m)
  exact ⟨n,fun i hi => inj _ _ (ph i) (ph n) (hn i hi)⟩

variable (N : Subgroup G) [N.Normal]

lemma cancel {H K : Subgroup G} (le : H ≤ K) (eq : H ⊓ N = K ⊓ N)
    (im : H.map (QuotientGroup.mk' N) = K.map (QuotientGroup.mk' N)) : H = K := by
  apply (cancellation_by_the_law H K le).1 N eq
  have e := congrArg (Subgroup.comap (QuotientGroup.mk' N)) im
  rw [comap_map_eq,comap_map_eq,QuotientGroup.ker_mk'] at e
  rw [← mul_normal, ← mul_normal, e]

lemma split {R : Subgroup G → Prop} {S : Subgroup (G ⧸ N) → Prop}
    (h : stable d R) (q : stable d S)
    (pr : ∀ H, P H → R (H ⊓ N))
    (ps : ∀ H, P H → S (H.map (QuotientGroup.mk' N))) : stable d P := by
  intro H ph mh
  obtain ⟨a,ha⟩ := h _ (fun i => pr _ (ph i))
    (carry mh (f := fun X => X ⊓ N) (fun _ _ le => inf_le_inf le le_rfl))
  obtain ⟨b,hb⟩ := q _ (fun i => ps _ (ph i))
    (carry mh (f := fun X => X.map (QuotientGroup.mk' N)) (fun _ _ le => map_mono le))
  refine ⟨max a b, fun i hi => ?_⟩
  have he := (ha i (by omega)).trans (ha _ (le_max_left a b)).symm
  have im := (hb i (by omega)).trans (hb _ (le_max_right a b)).symm
  cases d
  · exact cancel N ((show Antitone H from mh) hi) he im
  · exact (cancel N ((show Monotone H from mh) hi) he.symm im.symm).symm

omit [N.Normal] in
lemma inside {R : Subgroup N → Prop} (h : stable d R)
    (pr : ∀ H, P H → H ≤ N ∧ R (H.subgroupOf N)) : stable d P := by
  apply pull h (fun X => X.subgroupOf N) (fun _ _ le => comap_mono le) (fun X hx => (pr X hx).2)
  intro X Y hx hy he
  have eq := congrArg (Subgroup.map N.subtype) he
  rwa [map_subgroupOf_eq_of_le (pr X hx).1,map_subgroupOf_eq_of_le (pr Y hy).1] at eq

lemma descend {S : Subgroup (G ⧸ N) → Prop} (h : stable d P)
    (pr : ∀ H, S H → P (H.comap (QuotientGroup.mk' N))) : stable d S :=
  pull h _ (fun _ _ le => comap_mono le) pr
    (fun _ _ _ _ he => comap_injective (QuotientGroup.mk'_surjective N) he)

omit [N.Normal] in
lemma restrict {R : Subgroup N → Prop} (h : stable d P)
    (pr : ∀ H, R H → P (H.map N.subtype)) : stable d R :=
  pull h _ (fun _ _ le => map_mono le) pr
    (fun _ _ _ _ he => map_injective N.subtype_injective he)

theorem certificate (d : Bool) :
    (stable d (fun _ : Subgroup G => True) →
      (∀ H : Subgroup G, stable d (fun _ : Subgroup H => True)) ∧
      stable d (fun _ : Subgroup (G ⧸ N) => True)) ∧
    (stable d (fun _ : Subgroup N => True) →
      stable d (fun _ : Subgroup (G ⧸ N) => True) → stable d (fun _ : Subgroup G => True)) ∧
    (stable d (@Normal G _) → stable d (@Normal (G ⧸ N) _)) ∧
    (stable d (fun H => H.Normal ∧ H ≤ N) → stable d (@Normal (G ⧸ N) _) →
      stable d (@Normal G _)) ∧
    (stable d (@Normal N _) → stable d (@Normal (G ⧸ N) _) → stable d (@Normal G _)) ∧
    (stable d (@IsSubnormal G _) →
      (∀ H : Subgroup G, H.IsSubnormal → stable d (@IsSubnormal H _)) ∧
      stable d (@IsSubnormal (G ⧸ N) _)) ∧
    (stable d (@IsSubnormal N _) → stable d (@IsSubnormal (G ⧸ N) _) →
      stable d (@IsSubnormal G _)) := by
  have weak : stable d (fun H => H.Normal ∧ H ≤ N) → stable d (@Normal (G ⧸ N) _) →
      stable d (@Normal G _) := fun h q =>
    split N h q (fun _ _ => ⟨inferInstance,inf_le_right⟩)
      (fun _ hn => hn.map _ (QuotientGroup.mk'_surjective N))
  refine ⟨fun h => ⟨fun H => restrict H h (by simp),descend N h (by simp)⟩,?_,
    fun h => descend N h (fun _ hn => hn.comap _),weak,?_,?_,?_⟩
  · intro h q
    exact split N (inside N h (P := fun H => H ≤ N) (fun _ le => ⟨le,trivial⟩))
      q (fun _ _ => inf_le_right) (fun _ _ => trivial)
  · intro h
    exact weak (inside N h fun H hh => ⟨hh.2,hh.1.comap _⟩)
  · intro h
    exact ⟨fun H hs => restrict H h (fun _ ha => ha.trans' hs),
      descend N h (fun _ hs => hs.comap _)⟩
  · intro h q
    apply split N (inside N h (P := fun H => H ≤ N ∧ (H.subgroupOf N).IsSubnormal)
      (fun _ he => he)) q
    · intro H hs
      refine ⟨inf_le_right,?_⟩
      have e : (H ⊓ N).subgroupOf N = H.subgroupOf N := by
        ext x; simp [mem_subgroupOf]
      rw [e]
      exact hs.subgroupOf
    · exact fun _ hs => hs.map (QuotientGroup.mk'_surjective N)

end Arche.Lessons.Astra.SeriesChainConditions1.Closure
