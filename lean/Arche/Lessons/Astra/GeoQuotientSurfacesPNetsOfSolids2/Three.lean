import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Bridge
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Independence
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Kernel
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Binary
import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Coordinates
import Arche.Lessons.Linear.FiniteSubgroupsOfSU2

/-! The five invariant rings of finite subgroups of SU(2). As in the poles
certificate, Q is the unit quaternion model acting by the matrices psi.
The first two rows use a basis E of the original two-dimensional space.
For noncyclic rows the three-variable polynomial ring is ℂ[B,C][A]. -/
noncomputable section
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Three
open Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1 Poles MatrixGroup
open Arche.Lessons.Linear SU2CoversSO3
open Arche.Lessons.Invariants.KleinGroup (Pt SL)
open Arche.Lessons.Invariants.Invariant (fixed parts)
open MvPolynomial
open scoped Classical
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 60000
open Bridge (Form Forms ringOf obtainForms)
open Independence (independent)
open Cyclic (x y)
open Coordinates (Invariant)

variable (G : Subgroup Q) [Finite G]

def CyclicRow : Prop :=
  let m := Nat.card G
  IsCyclic G ∧ ∃ E : W ≃ₗ[ℂ] W,
    (x^m).IsHomogeneous m ∧ (y^m).IsHomogeneous m ∧ (x*y).IsHomogeneous 2 ∧
    (∀ P, Invariant G E P ↔ P ∈ Algebra.adjoin ℂ ({x^m,y^m,x*y} : Set Form)) ∧
    x^m*y^m = (x*y)^m ∧ (∀ P : Cyclic.Rel, Cyclic.substXY m P = 0 ↔ Cyclic.rel m ∣ P)

def DihedralRow (n : ℕ) : Prop :=
  let A := Binary.A n
  let B := Binary.B n
  let Z := Binary.Z
  ∃ E : W ≃ₗ[ℂ] W, A.IsHomogeneous (2*n+2) ∧ B.IsHomogeneous (2*n) ∧ Z.IsHomogeneous 4 ∧
    (∀ P, Invariant G E P ↔ P ∈ Algebra.adjoin ℂ ({A,B,Z} : Set Form)) ∧
    A^2+B^2*Z+Z^(n+1) = 0 ∧
    ∀ P, Kernel.eval A B Z P = 0 ↔ Kernel.relation (Kernel.tD n) ∣ P

def Presents (A B Z : Form) (a b c : ℕ) (T : Form) : Prop :=
  Algebra.adjoin ℂ {A,B,Z} = ringOf G ∧ A.IsHomogeneous a ∧ B.IsHomogeneous b ∧
  Z.IsHomogeneous c ∧ A^2 + Kernel.sub B Z T = 0 ∧
  ∀ P, Kernel.eval A B Z P = 0 ↔ Kernel.relation T ∣ P

omit [Finite G] in
lemma cyclic (hm : 2 ≤ Nat.card G) (hc : IsCyclic G) : CyclicRow G := by
  obtain ⟨E,ζ,hζ,inv⟩ := Coordinates.cyclic G hc hm
  obtain ⟨a,b,c,f,g,r⟩ := Cyclic.certificate hm hζ
  exact ⟨hc,E,a,b,c,fun P => (inv P).trans (f P),g,r⟩

lemma binary (minus : (-1:Q) ∈ G) (m : ℕ) (hm : 2 ≤ m)
    (size : Nat.card G = 4*m) (row : ordered G = [2,2,m]) : DihedralRow G m := by
  obtain ⟨o,ho⟩ := (mem_ordered G m).mp (by simp [row])
  obtain ⟨E,ζ,hζ,inv⟩ := Coordinates.dihedral G minus m hm size o.out ho
  obtain ⟨a,b,c,f,e⟩ := Binary.certificate hm hζ
  have nz : Binary.Z ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  refine ⟨E,a,b,c,fun P => (inv P).trans (f P),e,
    Kernel.d m hm (independent b c (by omega) nz ?_) e⟩
  refine ⟨![1,0],?_,?_⟩
  · have ne : 2*m ≠ 0 := by omega
    simp [Binary.B,x,y,zero_pow ne,Complex.I_ne_zero]
  · simp [Binary.Z,x,y]

def Six : Prop := ∃ F H J, Forms G 3 F H J ∧ ∃ r : ℂ, r^3 = -4 ∧
    Presents G (C Complex.I * (H^3-J^3)) (C r * (H*J)) F 12 8 6 Kernel.tE6
def Seven : Prop := ∃ F H J, Forms G 4 F H J ∧
    Presents G (F*J) (J^2) H 18 12 8 Kernel.tE7
def Eight : Prop := ∃ F H J, Forms G 5 F H J ∧
    Presents G F H J 30 20 12 Kernel.tE8

lemma six (minus : (-1:Q) ∈ G) (row : ordered G = [2,3,3]) (sz : N G = 12) : Six G := by
  obtain ⟨F,H,J,h⟩ := obtainForms minus row (by decide) (by rw [sz];decide)
  have d := h.result
  rw [sz] at d
  obtain ⟨r,hr⟩ := Exceptional.root
  obtain ⟨s,a,b,c,e⟩ := Exceptional.tetra d r hr
  refine ⟨F,H,J,h,r,hr,s,a,b,c,?_,Kernel.e6 (independent b c (by decide) h.nonzero.1 ?_) e⟩
  · simpa [Kernel.sub,Kernel.tE6,add_assoc] using e
  · obtain ⟨p,hp,hq,ht⟩ := h.atFirst
    have nr : r ≠ 0 := by rintro rfl; norm_num at hr
    exact ⟨p,by simp [nr,hq,ht],hp⟩

lemma seven (minus : (-1:Q) ∈ G) (row : ordered G = [2,3,4]) (sz : N G = 24) : Seven G := by
  obtain ⟨F,H,J,h⟩ := obtainForms minus row (by decide) (by rw [sz];decide)
  have d := h.result
  rw [sz] at d
  obtain ⟨s,a,b,c,e⟩ := Exceptional.octa d
  refine ⟨F,H,J,h,s,a,b,c,?_,Kernel.e7 (independent b c (by decide) h.nonzero.2.1 ?_) e⟩
  · simpa [Kernel.sub,Kernel.tE7,add_assoc] using e
  · obtain ⟨p,hp,hq⟩ := h.atSecond
    exact ⟨p,by rw [map_pow];exact pow_ne_zero _ hq,hp⟩

lemma eight (minus : (-1:Q) ∈ G) (row : ordered G = [2,3,5]) (sz : N G = 60) : Eight G := by
  obtain ⟨F,H,J,h⟩ := obtainForms minus row (by decide) (by rw [sz];decide)
  have d := h.result
  rw [sz] at d
  obtain ⟨s,a,b,c,e⟩ := Exceptional.icosa d
  refine ⟨F,H,J,h,s,a,b,c,?_,Kernel.e8 (independent b c (by decide) h.nonzero.2.2 ?_) e⟩
  · simpa [Kernel.sub,Kernel.tE8,add_assoc] using e
  · obtain ⟨p,hp,hq⟩ := h.atThird
    exact ⟨p,hq,hp⟩


/-- The pole list determines the presentation. The two cyclic alternatives
with minus one have zero and two pole orbits respectively. -/
theorem certificate (hm : 2 ≤ Nat.card G) :
    (( (-1:Q) ∉ G ∨ ordered G = [] ∨ ordered G = [N G,N G]) ∧ CyclicRow G) ∨
    ((-1:Q) ∈ G ∧
      ((∃ m ≥ 2, ordered G = [2,2,m] ∧ Nat.card G = 4*m ∧ DihedralRow G m) ∨
       (ordered G = [2,3,3] ∧ Nat.card G = 24 ∧ Six G) ∨
       (ordered G = [2,3,4] ∧ Nat.card G = 48 ∧ Seven G) ∨
       (ordered G = [2,3,5] ∧ Nat.card G = 120 ∧ Eight G))) := by
  by_cases minus : (-1:Q) ∈ G
  · have size : Nat.card G = 2 * N G := twice G minus
    by_cases h : N G = 1
    · exact .inl ⟨.inr (.inl (trivial_case G h)),cyclic G hm
        (isCyclic_of_prime_card (p := 2) (by omega))⟩
    rcases solve G minus (by omega) with two|⟨m,lo,row,sz⟩|⟨row,sz⟩|⟨row,sz⟩|⟨row,sz⟩
    · exact .inl ⟨.inr (.inr two),cyclic G hm (two_orbits G minus two)⟩
    · exact .inr ⟨minus,.inl ⟨m,lo,row,by omega,binary G minus m lo (by omega) row⟩⟩
    · exact .inr ⟨minus,.inr (.inl ⟨row,by omega,six G minus row sz⟩)⟩
    · exact .inr ⟨minus,.inr (.inr (.inl ⟨row,by omega,seven G minus row sz⟩))⟩
    · exact .inr ⟨minus,.inr (.inr (.inr ⟨row,by omega,eight G minus row sz⟩))⟩
  · have odd : Odd (Nat.card G) := Nat.not_even_iff_odd.mp
      (fun even => minus (FiniteSubgroupsOfSU2.involution G even).1)
    exact .inl ⟨.inl minus,cyclic G hm (FiniteSubgroupsOfSU2.odd G odd).2.1⟩

end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids2.Three
