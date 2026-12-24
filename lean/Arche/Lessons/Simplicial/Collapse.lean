import Mathlib
import Arche.Lessons.Simplicial.Chains

import Arche.Lessons.Simplicial.Cone
noncomputable section
namespace Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} [Finite V] [LinearOrder V] {R : Type} [CommRing R]
open Arche.Lessons.Simplicial.Boundary

variable {K L : Complex V} {s : Finset V} {a : V} {k : ℕ}

structure Free (K : Complex V) (s : Finset V) (a : V) : Prop where
  ne : s.Nonempty
  out : a ∉ s
  large : insert a s ∈ K.faces
  only : ∀ t ∈ K.faces, s ⊆ t → t = s ∨ t = insert a s

variable (h : Free K s a)
include h
def remove (h : Free K s a) : Complex V where
  faces := {t | t ∈ K.faces ∧ ¬ s ⊆ t}
  empty := ⟨K.empty,by simpa using h.ne⟩
  down := fun hx sub => ⟨K.down hx.1 sub,fun g => hx.2 (g.trans sub)⟩

lemma sub : (remove h).faces ⊆ K.faces := fun _ h => h.1

lemma pairRemoved (t : Finset V) :
    t ∈ (remove h).faces ↔ t ∈ K.faces ∧ t ≠ s ∧ t ≠ insert a s := by
  constructor
  · rintro ⟨ht,g⟩
    exact ⟨ht,fun e => g e.ge,fun e => g (e.symm ▸ Finset.subset_insert _ _)⟩
  · rintro ⟨ht,hs,ha⟩
    exact ⟨ht,fun g => (h.only t ht g).elim hs ha⟩

variable (R)
def upper (R : Type) [CommRing R] (s : Finset V) (a : V) :=
  vtx R a * basis R s

lemma orientation :
    upper R s a = basis R (insert a s) ∨ upper R s a = -basis R (insert a s) := by
  have hn : (a :: ordered s).Nodup := List.nodup_cons.mpr
    ⟨by rw [← List.mem_toFinset,ordered_set]; exact h.out,
      List.nodup_ofFn.mpr (s.orderEmbOfFin rfl).injective⟩
  simpa only [word,List.toFinset_cons,ordered_set,← canonical,upper] using oriented R hn

lemma upperMem : upper R s a ∈ C R K (s.card+1) := by
  have ht := basis_mem R h.large
  rw [Finset.card_insert_of_notMem h.out] at ht
  rcases orientation R h with g|g
  · rwa [g]
  · rw [g]; exact Submodule.neg_mem _ ht

-- Modulo the remaining faces the differential sends the upper generator to the lower.
lemma pairDiff (r : Bool) :
    basis R s - diff R r (s.card+1) (upper R s a) ∈ C R (remove h) s.card := by
  have pos := h.ne.card_pos
  rw [diff,ite_eq_left (Or.inr (by omega : 1 < s.card+1)),upper,d_join,sub_sub_cancel]
  have hx := d_mem R (basis_mem R (K := simplex s) (s := s) (Finset.Subset.refl _))
  have g : ∀ t ∈ (simplex s).faces, t.card ≤ s.card-1 → insert a t ∈ (remove h).faces := by
    intro t ht hc
    exact ⟨K.down h.large (Finset.insert_subset_insert a ht),fun e => by
      have es : s ⊆ t := fun v hv => (Finset.mem_insert.mp (e hv)).resolve_left
        (fun eq => h.out (eq ▸ hv))
      have := Finset.card_le_card es
      omega⟩
  simpa [Nat.sub_add_cancel pos] using join_mem R a g hx

variable {R}
lemma detect {c : R} (hc : c • basis R s ∈ C R (remove h) s.card) : c = 0 := by
  by_contra hn
  have hs := (supports.mp hc s (by simp [hn])).1
  exact hs.2 (Finset.Subset.refl _)

lemma separate {t : Finset V} (ht : ∀ u ∈ K.faces, u.card = k →
    u ∉ (remove h).faces → u = t) {x : E R V} (hx : x ∈ C R K k) :
    ∃ c : R, x - c • basis R t ∈ C R (remove h) k := by
  rw [← span_faces] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    by_cases g : u.val ∈ (remove h).faces
    · have h' := basis_mem R g
      rw [u.property.2] at h'
      exact ⟨0,by simpa using h'⟩
    · exact ⟨1,by simp [ht _ u.property.1 u.property.2 g]⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ u v =>
    obtain ⟨c,hc⟩ := u
    obtain ⟨d,hd⟩ := v
    exact ⟨c+d,by rw [add_smul,add_sub_add_comm]; exact Submodule.add_mem _ hc hd⟩
  | smul b x _ u =>
    obtain ⟨c,hc⟩ := u
    exact ⟨b*c,by rw [mul_smul,← smul_sub]; exact Submodule.smul_mem _ b hc⟩

lemma relative (r : Bool) {x : E R V} (hx : x ∈ C R K k)
    (hz : diff R r k x ∈ C R (remove h) (k-1)) :
    ∃ y ∈ C R K (k+1), x - diff R r (k+1) y ∈ C R (remove h) k := by
  have size := Finset.card_insert_of_notMem h.out
  by_cases low : k = s.card
  · subst k
    obtain ⟨c,hc⟩ := separate h (t := s) (by
      intro u hu eq g
      exact (h.only _ hu (by by_contra hh; exact g ⟨hu,hh⟩)).resolve_right
        (fun e => by rw [e,size] at eq; omega)) hx
    refine ⟨_,Submodule.smul_mem _ c (upperMem R h),?_⟩
    rw [map_smul]
    have hh := Submodule.add_mem _ hc (Submodule.smul_mem _ c (pairDiff R h r))
    rw [smul_sub,sub_add_sub_cancel] at hh
    exact hh
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [map_zero,sub_zero]
  by_cases high : k = s.card+1
  · subst k
    obtain ⟨c,hc⟩ := separate h (t := insert a s) (by
      intro u hu eq g
      exact (h.only _ hu (by by_contra hh; exact g ⟨hu,hh⟩)).resolve_left
        (fun e => by rw [e] at eq; omega)) hx
    have ex : ∃ b : R, x - b • upper R s a ∈ C R (remove h) (s.card+1) := by
      rcases orientation R h with g|g
      · exact ⟨c,by rwa [g]⟩
      · exact ⟨-c,by simpa [g] using hc⟩
    obtain ⟨b,hb⟩ := ex
    have dh := (dz r hb).1
    rw [map_sub,map_smul] at dh
    have db := (C R (remove h) s.card).sub_mem hz dh
    rw [sub_sub_cancel] at db
    have hh := Submodule.add_mem _ (Submodule.smul_mem _ b (pairDiff R h r)) db
    rw [smul_sub,sub_add_cancel] at hh
    simpa [detect h hh] using hb
  · apply supports.mpr
    intro t ht
    obtain ⟨g,e⟩ := supports.mp hx t ht
    refine ⟨⟨g,fun hs => ?_⟩,e⟩
    rcases h.only t g hs with rfl|rfl <;> omega

/-- top.simplicial.collapse.proof. Inclusion induces an isomorphism in both conventions. -/
theorem isomorphism (R : Type) [CommRing R] (r : Bool) (k : ℕ) :
    Function.Bijective (incl R (sub h) r k) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      intro e
      obtain ⟨y,hy,ey⟩ := (zeroClass (liftZ (sub h) z)).mp e
      change diff R r (k+1) y = z.val at ey
      obtain ⟨t,ht,g⟩ := relative h r hy (by rw [ey]; exact z.property.1)
      apply (zeroClass z).mpr
      exact ⟨_,g,by rw [map_sub,ey,show diff R r (k+1) (diff R r (k+2) t) = 0 from
        (dz r ht).2,sub_zero]⟩
  · intro x
    induction x using Submodule.Quotient.induction_on with
    | _ z =>
      obtain ⟨t,ht,g⟩ := relative h r z.property.1
        (by rw [LinearMap.mem_ker.mp z.property.2]; exact Submodule.zero_mem _)
      let w : Z R (remove h) r k := ⟨_,g,LinearMap.mem_ker.mpr (by
        rw [map_sub,LinearMap.mem_ker.mp z.property.2,LinearMap.mem_ker.mp (dz r ht).2,sub_zero])⟩
      refine ⟨cls w,?_⟩
      symm
      exact (same z (liftZ (sub h) w)).mpr ⟨_,ht,(sub_sub_cancel _ _).symm⟩

omit h
def Step (K L : Complex V) : Prop := ∃ s a, ∃ h : Free K s a, L = remove h
abbrev Steps := Relation.ReflTransGen (Step (V := V))
def Collapsible (K : Complex V) := ∃ v, Steps K (simplex {v})

/-- top.simplicial.collapse.proof. Iteration down to a point implies acyclicity. -/
theorem acyclic (R : Type) [CommRing R] (hc : Collapsible K) (k : ℕ) :
    Subsingleton (H R K true k) := by
  obtain ⟨v,hv⟩ := hc
  induction hv using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact (Cone.contraction R (K := simplex {v}) (a := v)
      (fun _ ht => Finset.insert_subset (Finset.mem_singleton_self _) ht) k).1
  | head step _ ih =>
    obtain ⟨s,a,h,rfl⟩ := step
    exact (isomorphism h R true k).2.subsingleton

end Arche.Lessons.Simplicial.Collapse

namespace Arche.Lessons.Simplicial.Collapse
open Arche.Lessons.Simplicial.Chains
open Arche.Lessons.Simplicial.Boundary
/-- top.simplicial.collapse.proof. A free pair can be deleted without changing homology. -/
theorem certificate {V : Type} [Finite V] [LinearOrder V] (R : Type) [CommRing R]
    {K : Complex V} {s : Finset V} {a : V} (h : Free K s a) :
    (∀ t, t ∈ (remove h).faces ↔ t ∈ K.faces ∧ t ≠ s ∧ t ≠ insert a s) ∧
    (∀ r k, Function.Bijective (incl R (sub h) r k)) ∧
    (∀ L : Complex V, Collapsible L → ∀ k, Subsingleton (H R L true k)) :=
  ⟨pairRemoved h,isomorphism h R,fun _ => acyclic R⟩
end Arche.Lessons.Simplicial.Collapse
