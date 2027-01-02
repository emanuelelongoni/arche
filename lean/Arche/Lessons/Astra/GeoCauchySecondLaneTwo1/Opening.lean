import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Arm
import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Gluing
import Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Octahedron
import Arche.Lessons.Polytopes.Balinski

open Set InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace
namespace Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
open Arche.Lessons.GeoCauchy.Shared Arche.Lessons.GeoCauchy.Polygon
open Arche.Lessons.Illuminations.ArmAnyChain
open Arche.Lessons.Polytopes.Shared
noncomputable section

abbrev Vert (P : Set E) := ↥(P.extremePoints ℝ)
variable {P : Set E} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Facet (P H : Set E) := IsFace P H ∧ dim H = 2
def SameFace (x y : Vert P) := ∃ H, Facet P H ∧ x.val ∈ H ∧ y.val ∈ H
def Preserves (f : Vert P → F) := ∀ x y, SameFace x y → dist (f x) (f y) = dist x.val y.val

def ray {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (p : Vert P → V) (x : Vert P) (e : ℕ → Vert P) (i : ℕ) :=
  NormedSpace.normalize (p (e i) - p x)

/-- Incidence data from the oriented cyclic order at a vertex. The side
determinants use the supporting planes, before applying the polygon lemma. -/
structure Fan (x : Vert P) where
  n : ℕ
  three : 3 ≤ n
  e : ℕ → Vert P
  adj : ∀ i < n, (edgeGraph P).Adj x (e i)
  covers : ∀ y, (edgeGraph P).Adj x y → ∃ i < n, e i = y
  H : ℕ → Set E
  facets : ∀ i < n, Facet P (H i) ∧ x.val ∈ H i ∧ (e i).val ∈ H i ∧ (e (nxt n i)).val ∈ H i
  allFaces : ∀ K, Facet P K → x.val ∈ K → ∃ i < n, H i = K
  plane : ∀ i < n, H i ⊆ affineSpan ℝ ({x.val,(e i).val,(e (nxt n i)).val} : Set E)
  only : ∀ i < n, ∀ j < n, (e j).val ∈ H i → j = i ∨ j = nxt n i
  oriented : LeftOfSides n (ray Subtype.val x e)

variable {x : Vert P}

def dihedral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (D : Fan x) (p : Vert P → V) (i : ℕ) :=
  let u := ray p x D.e
  angF (u i) (u (nxt D.n i)) (u (prv D.n i))

def Allowed (D : Fan x) (f : Vert P → F) :=
  ∃ K, Facet P K ∧ x.val ∈ K ∧ ∀ i < D.n,
    dihedral D f i < dihedral D Subtype.val i → (D.e i).val ∈ K

omit [InnerProductSpace ℝ F] in
private lemma lengths (D : Fan x) (f : Vert P → F) (hf : Preserves f)
    (i : ℕ) (hi : i < D.n) :
    ‖f (D.e i) - f x‖ = ‖(D.e i).val - x.val‖ := by
  obtain ⟨h,hx,he,_⟩ := D.facets i hi
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact hf _ _ ⟨_,h,he,hx⟩

private lemma next_lt {n i : ℕ} (hi : i < n) : nxt n i < n := by
  unfold nxt
  split <;> omega

private lemma sides (D : Fan x) (f : Vert P → F) (hf : Preserves f)
    (i : ℕ) (hi : i < D.n) :
    dist' (ray Subtype.val x D.e i) (ray Subtype.val x D.e (nxt D.n i)) =
    angle (ray f x D.e i) (ray f x D.e (nxt D.n i)) := by
  obtain ⟨h,_,he,hj⟩ := D.facets i hi
  have a := lengths D f hf i hi
  have b := lengths D f hf _ (next_lt hi)
  have c := hf (D.e i) (D.e (nxt D.n i)) ⟨_,h,he,hj⟩
  rw [dist_eq_norm, dist_eq_norm, ← sub_sub_sub_cancel_right _ _ (f x),
    ← sub_sub_sub_cancel_right _ _ x.val] at c
  have z := congrArg (fun t : ℝ => t^2) c
  simp only [norm_sub_sq_real,a,b] at z
  have ip : ⟪f (D.e i) - f x, f (D.e (nxt D.n i)) - f x⟫ =
      ⟪(D.e i).val - x.val, (D.e (nxt D.n i)).val - x.val⟫ := by linarith
  simp only [dist',ray,angle_normalize_left,angle_normalize_right]
  unfold angle
  rw [a,b,ip]

private lemma connected (h : IsPolytope P) (d : dim P = 3) : (edgeGraph P).Connected := by
  have ne : (P.extremePoints ℝ).Nonempty := by
    by_contra! h0
    have e := ((Arche.Lessons.Polytopes.TwoDescriptions.twoDescriptions P).2 h).2
    rw [h0] at e
    simp at e
    rw [e] at d
    unfold dim at d
    rw [vectorSpan_empty] at d
    simp at d
  let : Nonempty (Vert P) := ne.to_subtype
  constructor
  intro v w
  have r := Arche.Lessons.Polytopes.Balinski.balinski h (by omega) ∅ (by simp)
  let m : ((edgeGraph P).induce (∅ : Set (Vert P))ᶜ) →g edgeGraph P :=
    ⟨Subtype.val, fun e => e⟩
  exact (r ⟨v,by simp⟩ ⟨w,by simp⟩).map m

private lemma cyclic {i r n : ℕ} (hi : i < n) (hr : r < n) :
    (i+r)%n = if i+r < n then i+r else i+r-n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma localCopy (D : Fan x) (f : Vert P → F) (hf : Preserves f)
    (ok : Allowed D f) :
    ∃ g : E → F, Isometry g ∧ g x.val = f x ∧ ∀ y, SameFace x y → g y.val = f y := by
  obtain ⟨K,hK,hx,hbad⟩ := ok
  obtain ⟨k,hk,rfl⟩ := D.allFaces K hK hx
  let r := nxt D.n k
  have hr : r < D.n := next_lt hk
  let a := ray Subtype.val x D.e
  let b := ray f x D.e
  have nz (i : ℕ) (hi : i < D.n) : (D.e i).val - x.val ≠ 0 :=
    sub_ne_zero.mpr (D.adj i hi).1.symm
  have C := neighbours D.three (fun i hi => norm_normalize_eq_one_iff.mpr (nz i hi)) D.oriented
  have ub (i : ℕ) (hi : i < D.n) : ‖b i‖ = 1 := by
    apply norm_normalize_eq_one_iff.mpr
    rw [← norm_ne_zero_iff, lengths D f hf i hi]
    exact norm_ne_zero_iff.mpr (nz i hi)
  obtain ⟨T,ht⟩ : ∃ T : E →ₗᵢ[ℝ] F, ∀ i < D.n, T (a i) = b i := by
    apply (Arm.certificate F D.n D.three).2 _ _ C ub r hr
    · intro i hi
      have n : (nxt D.n i + r) % D.n = nxt D.n ((i+r)%D.n) := by
        rw [cyclic (next_lt hi) hr, cyclic hi hr]
        unfold nxt
        split_ifs <;> omega
      simp only [n]
      exact sides D f hf _ (Nat.mod_lt _ (by omega))
    · intro i hi h
      have h' : i < D.n := by omega
      have hj := Nat.mod_lt (i+r) (by omega : 0 < D.n)
      have good : dihedral D Subtype.val ((i+r)%D.n) ≤ dihedral D f ((i+r)%D.n) := by
        by_contra! less
        have bad := D.only k hk _ hj (hbad _ hj less)
        rw [cyclic h' hr] at bad
        unfold r nxt at bad
        split_ifs at bad <;> omega
      have ne : (i+1+r)%D.n = nxt D.n ((i+r)%D.n) := by
        rw [cyclic h hr, cyclic h' hr]
        unfold nxt
        split_ifs <;> omega
      have pr : (i-1+r)%D.n = prv D.n ((i+r)%D.n) := by
        rw [cyclic (by omega : i-1 < D.n) hr, cyclic h' hr]
        unfold prv
        split_ifs <;> omega
      rw [Arche.Lessons.GeoCauchy.ArmRemove.corner_mid _ hi h]
      simp only [ne,pr]
      exact good
  let g := fun z => f x + T (z - x.val)
  have hg : Isometry g := Isometry.of_dist_eq fun y z => by
    simp [g, T.isometry.dist_eq]
  have base : g x.val = f x := by simp [g]
  have edge (i : ℕ) (hi : i < D.n) : g (D.e i).val = f (D.e i) := by
    have e := congrArg (fun z => ‖(D.e i).val - x.val‖ • z) (ht i hi)
    change ‖(D.e i).val - x.val‖ • T _ = _ at e
    unfold a b ray at e
    rw [← map_smul, norm_smul_normalize, ← lengths D f hf i hi, norm_smul_normalize] at e
    unfold g
    rw [e,add_sub_cancel]
  refine ⟨g,hg,base,?_⟩
  rintro y ⟨L,hL,hxl,hyl⟩
  obtain ⟨i,hi,rfl⟩ := D.allFaces L hL hxl
  obtain ⟨_,_,he,hn⟩ := D.facets i hi
  apply Gluing.extendFacet g hg _ _ _ _ _ (D.plane i hi hyl)
  · rw [base]; exact hf _ _ ⟨_,hL,hyl,hxl⟩
  · rw [edge i hi]; exact hf _ _ ⟨_,hL,hyl,he⟩
  · rw [edge _ (next_lt hi)]; exact hf _ _ ⟨_,hL,hyl,hn⟩

/-- Two shared facets give three linearly independent directions at x. -/
private lemma common (D : Fan x) (y : Vert P) (h : (edgeGraph P).Adj x y) :
    affineSpan ℝ (Subtype.val '' {z | SameFace x z ∧ SameFace y z}) = ⊤ := by
  obtain ⟨i,hi,rfl⟩ := D.covers y h
  have hn := D.three
  have hp : prv D.n i < D.n := by unfold prv; split <;> omega
  have he : nxt D.n (prv D.n i) = i := by unfold nxt prv; split_ifs <;> omega
  obtain ⟨fa,xa,ia,na⟩ := D.facets i hi
  obtain ⟨fb,xb,pb,ib⟩ := D.facets _ hp
  rw [he] at ib
  apply Shared.span_four _ x.val (D.e i).val (D.e (nxt D.n i)).val (D.e (prv D.n i)).val
  · exact ⟨x, ⟨⟨_,fa,xa,xa⟩,⟨_,fa,ia,xa⟩⟩,rfl⟩
  · exact ⟨D.e i, ⟨⟨_,fa,xa,ia⟩,⟨_,fa,ia,ia⟩⟩,rfl⟩
  · exact ⟨D.e (nxt D.n i), ⟨⟨_,fa,xa,na⟩,⟨_,fa,ia,na⟩⟩,rfl⟩
  · exact ⟨D.e (prv D.n i), ⟨⟨_,fb,xb,pb⟩,⟨_,fb,ib,pb⟩⟩,rfl⟩
  · have hd := D.oriented i hi _ hp (by unfold prv; split <;> omega)
      (by unfold prv nxt; split_ifs <;> omega)
    have factor (a b c : E) :
        det (NormedSpace.normalize a) (NormedSpace.normalize b) (NormedSpace.normalize c) =
          ‖a‖⁻¹ * ‖b‖⁻¹ * ‖c‖⁻¹ * det a b c := by
      simp only [NormedSpace.normalize, det_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    unfold ray at hd
    rw [factor] at hd
    exact right_ne_zero_of_mul hd.ne'

def RigidPlacement (f : Vert P → F) :=
  ∃ g : E → F, Isometry g ∧ ∀ x : Vert P, g x.val = f x

theorem noOpening (h : IsPolytope P) (d : dim P = 3)
    (D : ∀ x : Vert P, Fan x) (f : Vert P → F) (hf : Preserves f) :
    ((∀ x, ∀ i < (D x).n, dihedral (D x) Subtype.val i ≤ dihedral (D x) f i) →
      RigidPlacement f) ∧ ((∀ x, Allowed (D x) f) → RigidPlacement f) := by
  have main (ok : ∀ x, Allowed (D x) f) : RigidPlacement f := by
    choose g hg base star using fun x => localCopy (D x) f hf (ok x)
    refine Gluing.glue (connected h d) Subtype.val f g hg base ?_
    intro x y he
    exact ⟨_,common (D x) y he,fun z hz => ⟨star x z hz.1,star y z hz.2⟩⟩
  refine ⟨fun all => main fun x => ?_,main⟩
  obtain ⟨H,hx,_⟩ := (D x).facets 0 (by have := (D x).three; omega)
  exact ⟨_,H,hx,fun i hi bad => False.elim ((all x i hi).not_gt bad)⟩

theorem certificate :
    (∀ (P : Set E), IsPolytope P → dim P = 3 →
      ∀ (D : ∀ x : Vert P, Fan x) (f : Vert P → F), Preserves f →
        ((∀ x, ∀ i < (D x).n, dihedral (D x) Subtype.val i ≤ dihedral (D x) f i) →
          RigidPlacement f) ∧ ((∀ x, Allowed (D x) f) → RigidPlacement f)) ∧
    Octahedron.Example :=
  ⟨fun _ h d => noOpening h d, Octahedron.certificate⟩

end
end Arche.Lessons.Astra.GeoCauchySecondLaneTwo1.Opening
