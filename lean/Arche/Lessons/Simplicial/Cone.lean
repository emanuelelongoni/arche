import Mathlib
import Arche.Lessons.Simplicial.Chains

import Arche.Lessons.Simplicial.Boundary
noncomputable section
namespace Arche.Lessons.Simplicial.Cone
open Arche.Lessons.Simplicial.Chains
variable {V W : Type} (R : Type) [CommRing R]

variable [Finite V] [LinearOrder V] {K : Complex V} {k : ℕ}

def Apex (K : Complex V) (a : V) := ∀ s ∈ K.faces, insert a s ∈ K.faces

lemma trivialH {red : Bool}
    (h : ∀ x : Z R K red k, x.val ∈ B R K red k) :
    Subsingleton (H R K red k) := by
  suffices ∀ x : H R K red k, x = 0 from ⟨fun x y => (this x).trans (this y).symm⟩
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x => exact (Submodule.Quotient.mk_eq_zero _).mpr (h x)

/-- top.simplicial.cone.proof, contraction including the empty word. -/
theorem contraction {a : V} (ha : Apex K a) (k : ℕ) :
    Subsingleton (H R K true k) ∧ Subsingleton (H R K false (k+2)) := by
  have fill {j : ℕ} (x : E R V) (hx : x ∈ C R K j) (hz : d R x = 0) :
      ∃ y ∈ C R K (j+1), d R y = x :=
    ⟨_,join_mem R a (fun s hs _ => ha s hs) hx, by rw [d_join,hz,mul_zero,sub_zero]⟩
  constructor <;> apply trivialH <;> intro x
  · simpa [B,diff,Submodule.mem_map] using
      fill x.val x.property.1 (by simpa [diff] using LinearMap.mem_ker.mp x.property.2)
  · simpa [B,diff,Submodule.mem_map] using
      fill x.val x.property.1 (by simpa [diff] using LinearMap.mem_ker.mp x.property.2)

lemma expand {x : E R V} (hx : x ∈ C R K k)
    (s : Finset V) (h : ∀ t : Face K k, t.val = s) :
    ∃ r : R, r • basis R s = x := by
  rw [← span_faces] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    exact ⟨1,by simp [h t]⟩
  | zero => exact ⟨0,zero_smul _ _⟩
  | add x y _ _ u v =>
    obtain ⟨r,rfl⟩ := u
    obtain ⟨s,rfl⟩ := v
    exact ⟨r+s,add_smul _ _ _⟩
  | smul a x _ u =>
    obtain ⟨r,rfl⟩ := u
    exact ⟨a*r,mul_smul _ _ _⟩

omit [Finite V] in
lemma scalarUnique (s : Finset V) {r : R} (h : r • basis R s = 0) : r = 0 := by
  simpa using congrArg ((basis R).coord s) h

/-- top.simplicial.cone.proof, ordinary degree zero. -/
def ordinary {a : V} (ha : Apex K a) : R ≃ₗ[R] H R K false 1 := by
  have hv : vtx R a ∈ C R K 1 := by
    simpa [word] using gen R (K := K) (l := [a]) (by simpa using ha _ K.empty)
  have dv : d R (vtx R a) = 1 := by simpa using d_join R a (1 : E R V)
  let z : Z R K false 1 := ⟨_,hv,by simp [diff]⟩
  let q := ((B R K false 1).comap (Z R K false 1).subtype).mkQ
  apply LinearEquiv.ofBijective ((LinearMap.id : R →ₗ[R] R).smulRight (q z))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    change r • q z = 0 at hr
    rw [← map_smul] at hr
    have hh : r • vtx R a ∈ B R K false 1 := (Submodule.Quotient.mk_eq_zero ((B R K false 1).comap (Z R K false 1).subtype)).mp hr
    obtain ⟨y,hy,he⟩ := hh
    have hz := Boundary.square R true hy
    simp [diff] at he hz
    rw [he,map_smul,dv] at hz
    apply scalarUnique R (∅ : Finset V)
    simpa [canonical,ordered,word] using hz
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ x =>
      obtain ⟨r,hr⟩ := expand R (d_mem R x.property.1) ∅
        (fun t => Finset.card_eq_zero.mp t.property.2)
      simp [canonical,ordered,word] at hr
      refine ⟨r,?_⟩
      change r • q z = q x
      rw [← map_smul]
      apply (Submodule.Quotient.eq _).mpr
      change r • vtx R a - x.val ∈ B R K false 1
      refine ⟨_,join_mem R a (fun s hs _ => ha s hs)
        ((C R K 1).sub_mem ((C R K 1).smul_mem r hv) x.property.1),?_⟩
      simp [diff,d_join,dv,← hr]

def shell (s : Finset V) (hs : s.Nonempty) : Complex V where
  faces := {t | t ⊂ s}
  empty := Finset.empty_ssubset.mpr hs
  down := fun h g => lt_of_le_of_lt g h

lemma vanish (h : ∀ t ∈ K.faces, t.card < k) {x : E R V} (hx : x ∈ C R K k) :
    x = 0 := by
  rw [← span_faces] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,rfl⟩ := hx
    exact False.elim ((h _ t.property.1).ne t.property.2)
  | zero => rfl
  | add x y _ _ u v => simp [u,v]
  | smul a x _ u => simp [u]

variable (s : Finset V) (hs : s.Nonempty)
lemma below (hk : k < s.card) : C R (shell s hs) k = C R (simplex s) k := by
  rw [← span_faces,← span_faces]
  congr 1
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨⟨t.val,(show t.val ⊂ s from t.property.1).1,t.property.2⟩,rfl⟩
  · rintro ⟨t,rfl⟩
    exact ⟨⟨t.val,⟨t.property.1,fun u => (t.property.2.trans_lt hk).not_ge (Finset.card_le_card u)⟩,t.property.2⟩,rfl⟩

/-- top.simplicial.cone.proof, all other degrees of the boundary. -/
theorem offTop (hk : k+1 ≠ s.card) : Subsingleton (H R (shell s hs) true k) := by
  apply trivialH
  intro x
  rcases lt_or_gt_of_ne hk with h|h
  · obtain ⟨a,ha⟩ := hs
    have hx := x.property.1
    rw [below R s ⟨a,ha⟩ (by omega : k < s.card)] at hx
    have hz : d R x.val = 0 := by simpa [diff] using LinearMap.mem_ker.mp x.property.2
    unfold B
    rw [below R s ⟨a,ha⟩ h]
    exact ⟨_,join_mem R a (fun _ ht _ => Finset.insert_subset ha ht) hx,
      by simp [diff,d_join,hz]⟩
  · rw [vanish R (fun t ht => lt_of_lt_of_le (Finset.card_lt_card ht)
      (by omega : s.card ≤ k)) x.property.1]
    exact Submodule.zero_mem _

/-- top.simplicial.cone.proof, the top class is the boundary of the full simplex. -/
def top (hk : k+1 = s.card) : R ≃ₗ[R] H R (shell s hs) true k := by
  let a := hs.choose
  have ha : a ∈ s := hs.choose_spec
  have ap : Apex (simplex s) a := fun _ h => Finset.insert_subset ha h
  have ht := basis_mem R (K := simplex s) (s := s) (Finset.Subset.refl _)
  rw [← hk] at ht
  have hd := d_mem R ht
  rw [Nat.add_sub_cancel,← below R s ⟨a,ha⟩ (by omega : k < s.card)] at hd
  have hz := Boundary.square R true ht
  simp [diff] at hz
  let z : Z R (shell s ⟨a,ha⟩) true k :=
    ⟨_,hd,by simpa [diff] using hz⟩
  let P := (B R (shell s ⟨a,ha⟩) true k).comap (Z R (shell s ⟨a,ha⟩) true k).subtype
  apply LinearEquiv.ofBijective ((LinearMap.id : R →ₗ[R] R).smulRight (P.mkQ z))
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro r hr
    change r • P.mkQ z = 0 at hr
    rw [← map_smul] at hr
    have hh : r • d R (basis R s) ∈ B R (shell s ⟨a,ha⟩) true k :=
      (Submodule.Quotient.mk_eq_zero P).mp hr
    obtain ⟨y,hy,he⟩ := hh
    have ey := vanish R (K := shell s ⟨a,ha⟩) (k := k+1)
      (fun _ h => (Finset.card_lt_card h).trans_eq hk.symm) hy
    rw [ey,map_zero,← map_smul] at he
    have hj := join_mem R a (fun t h _ => ap t h) ((C R _ _).smul_mem r ht)
    have ez := vanish R (K := simplex s) (k := k+1+1)
      (fun _ h => lt_of_le_of_lt (Finset.card_le_card h) (by omega : s.card < k+1+1)) hj
    apply scalarUnique R s
    have g := congrArg (d R) ez
    rwa [d_join,← he,mul_zero,sub_zero,map_zero] at g
  · intro y
    induction y using Submodule.Quotient.induction_on with
    | _ x =>
      have hx := x.property.1
      rw [below R s ⟨a,ha⟩ (by omega : k < s.card)] at hx
      have dx : d R x.val = 0 := by simpa [diff] using LinearMap.mem_ker.mp x.property.2
      obtain ⟨r,hr⟩ := expand R (join_mem R a (fun t h _ => ap t h) hx) s
        (fun t => Finset.eq_of_subset_of_card_le t.property.1
          (t.property.2.trans hk).symm.le)
      refine ⟨r,?_⟩
      change r • P.mkQ z = P.mkQ x
      rw [← map_smul]
      apply congrArg P.mkQ
      apply Subtype.ext
      change r • d R (basis R s) = x.val
      rw [← map_smul,hr,d_join,dx,mul_zero,sub_zero]

end Arche.Lessons.Simplicial.Cone

namespace Arche.Lessons.Simplicial.Cone
open Arche.Lessons.Simplicial.Chains
/-- top.simplicial.cone.proof. The contraction and the punctured simplex calculation. -/
theorem certificate {V : Type} [Finite V] [LinearOrder V] (R : Type) [CommRing R] :
    (∀ (K : Complex V) (a : V), Apex K a →
      Nonempty (R ≃ₗ[R] H R K false 1) ∧
      ∀ k, Subsingleton (H R K true k) ∧ Subsingleton (H R K false (k+2))) ∧
    (∀ (s : Finset V) (hs : s.Nonempty) (m : ℕ), m+1 = s.card →
      Nonempty (R ≃ₗ[R] H R (shell s hs) true m) ∧
      ∀ k, k ≠ m → Subsingleton (H R (shell s hs) true k)) :=
  ⟨fun _ _ h => ⟨⟨ordinary R h⟩,contraction R h⟩,
    fun s hs _ h => ⟨⟨top R s hs h⟩,fun _ ne => offTop R s hs (by omega)⟩⟩
end Arche.Lessons.Simplicial.Cone
