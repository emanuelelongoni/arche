import Mathlib
import Arche.Lessons.CertFour.LinBasics.Centre
open Arche.Lessons.CertFour.LinBasics.Centre
namespace Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det
open Matrix Subgroup QuotientGroup
open Matrix.SpecialLinearGroup
noncomputable section

variable (F : Type*) [Field F] (n : ℕ)

abbrev G := GL (Fin n) F
abbrev S := SpecialLinearGroup (Fin n) F
abbrev Z := center (G F n)
abbrev SZ := (center (S F n)).map toGL
abbrev PGL := G F n ⧸ Z F n
abbrev PSL := S F n ⧸ center (S F n)
abbrev piG := mk' (Z F n)
abbrev res : S F n →* PGL F n := (piG F n).comp toGL
abbrev img := (res F n).range
abbrev nth := (powMonoidHom n : Fˣ →* Fˣ).range

lemma kernel (hn : 1 ≤ n) : (res F n).ker = center (S F n) := by
  ext s
  change (QuotientGroup.mk (toGL s) : PGL F n) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff]
  exact ((byTransvections F n hn).2.1.2 s).symm

def identify (hn : 1 ≤ n) : PSL F n ≃* img F n :=
  (quotientMulEquivOfEq (kernel F n hn).symm).trans (quotientKerEquivRange (res F n))

lemma identify_mk (hn : 1 ≤ n) (s : S F n) :
    (identify F n hn (QuotientGroup.mk s)).val = piG F n (toGL s) := rfl

lemma image_criterion (g : G F n) :
    piG F n g ∈ img F n ↔ ∃ s : S F n, ∃ z ∈ Z F n, toGL s * z = g := by
  change (∃ s : S F n, piG F n (toGL s) = piG F n g) ↔ _
  simp only [piG,QuotientGroup.mk'_eq_mk']

lemma centers_le : SZ F n ≤ Z F n := by
  rintro _ ⟨s,hs,rfl⟩
  exact (toGL_mem_center_iff s).mpr hs

lemma scalar_det (a : Fˣ) :
    GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) a) = a^n := by
  rw [GeneralLinearGroup.det_scalar,Fintype.card_fin]

lemma centers_equal : SZ F n = Z F n ↔ ∀ a : Fˣ, a^n = 1 := by
  constructor
  · intro eq a
    have mem : GeneralLinearGroup.scalar (Fin n) a ∈ SZ F n := by
      rw [eq,Z,GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨a,rfl⟩
    obtain ⟨s,_,hs⟩ := mem
    rw [←scalar_det,←hs,coeToGL_det]
  · intro h
    apply le_antisymm (centers_le F n)
    intro z hz
    have d : GeneralLinearGroup.det z = 1 := by
      rw [Z,GeneralLinearGroup.center_eq_range_scalar] at hz
      obtain ⟨a,rfl⟩ := hz
      rw [scalar_det,h]
    have mem : z ∈ (toGL : S F n →* G F n).range := by rw [range_toGL_eq_ker_det]; exact d
    obtain ⟨s,rfl⟩ := mem
    exact ⟨s,(toGL_mem_center_iff s).mp hz,rfl⟩

/-- Literal cosets, all viewed as subsets of GL. -/
def coset (H : Subgroup (G F n)) (g : G F n) : Set (G F n) :=
  {x | ∃ z ∈ H, g*z = x}

def specialCosets := Set.range (fun s : S F n => coset F n (SZ F n) (toGL s))
def imageCosets := Set.range (fun s : S F n => coset F n (Z F n) (toGL s))

lemma disjointCosets (ne : SZ F n ≠ Z F n) :
    Disjoint (specialCosets F n) (Set.range (coset F n (Z F n))) := by
  obtain ⟨a,ha⟩ := not_forall.mp (mt (centers_equal F n).mpr ne)
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨s,rfl⟩ ⟨g,eq⟩
  have detOne (x : G F n) (hx : x ∈ coset F n (Z F n) g) : GeneralLinearGroup.det x = 1 := by
    rw [eq] at hx
    obtain ⟨z,⟨t,_,rfl⟩,rfl⟩ := hx
    rw [map_mul,coeToGL_det,coeToGL_det,mul_one]
  have hg := detOne g ⟨1,one_mem _,mul_one _⟩
  have hz : GeneralLinearGroup.scalar (Fin n) a ∈ Z F n := by
    rw [Z,GeneralLinearGroup.center_eq_range_scalar]
    exact ⟨a,rfl⟩
  have e := detOne _ ⟨_,hz,rfl⟩
  rw [map_mul,hg,one_mul,scalar_det] at e
  exact ha e

lemma literal : specialCosets F n = imageCosets F n ↔ SZ F n = Z F n := by
  constructor
  · intro eq
    by_contra ne
    have e : coset F n (Z F n) (toGL 1) ∈ specialCosets F n := by rw [eq]; exact ⟨1,rfl⟩
    exact Set.disjoint_left.mp (disjointCosets F n ne) e ⟨_,rfl⟩
  · intro eq
    unfold specialCosets imageCosets
    rw [eq]

def delta : PGL F n →* Fˣ ⧸ nth F n :=
  QuotientGroup.lift _ ((mk' (nth F n)).comp GeneralLinearGroup.det) (by
    intro z hz
    rw [Z,GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a,rfl⟩ := hz
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨a,(scalar_det F n a).symm⟩)

lemma delta_pi (g : G F n) :
    delta F n (piG F n g) = QuotientGroup.mk (GeneralLinearGroup.det g) := rfl

lemma delta_onto (hn : 1 ≤ n) : Function.Surjective (delta F n) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  intro x
  refine QuotientGroup.induction_on x ?_
  intro a
  obtain ⟨g,rfl⟩ := GeneralLinearGroup.det_surjective (n := Fin n) a
  exact ⟨piG F n g,rfl⟩

lemma delta_kernel : (delta F n).ker = img F n := by
  ext x
  refine QuotientGroup.induction_on x ?_
  intro g
  change delta F n (piG F n g) = 1 ↔ piG F n g ∈ img F n
  rw [delta_pi,QuotientGroup.eq_one_iff,image_criterion]
  constructor
  · rintro ⟨a,ha⟩
    change a^n = GeneralLinearGroup.det g at ha
    let z := GeneralLinearGroup.scalar (Fin n) a
    have hz : z ∈ Z F n := by
      rw [Z,GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨a,rfl⟩
    have d : g*z⁻¹ ∈ (toGL : S F n →* G F n).range := by
      rw [range_toGL_eq_ker_det,MonoidHom.mem_ker,map_mul,map_inv,
        show GeneralLinearGroup.det z = a^n from scalar_det F n a,ha,mul_inv_cancel]
    obtain ⟨s,hs⟩ := d
    exact ⟨s,z,hz,by rw [hs,inv_mul_cancel_right]⟩
  · rintro ⟨s,z,hz,rfl⟩
    rw [Z,GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a,rfl⟩ := hz
    rw [map_mul,coeToGL_det,one_mul,scalar_det]
    exact ⟨a,rfl⟩

instance normal : (img F n).Normal := by
  rw [←delta_kernel]
  infer_instance

def quotientIso (hn : 1 ≤ n) : (PGL F n ⧸ img F n) ≃* (Fˣ ⧸ nth F n) :=
  (quotientMulEquivOfEq (delta_kernel F n).symm).trans
    (quotientKerEquivOfSurjective (delta F n) (delta_onto F n hn))

lemma whole (hn : 1 ≤ n) : img F n = ⊤ ↔ ∀ a : Fˣ, ∃ c : Fˣ, c^n = a := by
  rw [←delta_kernel]
  constructor
  · intro eq a
    obtain ⟨x,hx⟩ := delta_onto F n hn (QuotientGroup.mk a)
    have mem : x ∈ (delta F n).ker := by rw [eq]; exact mem_top _
    exact (QuotientGroup.eq_one_iff a).mp (hx.symm.trans (MonoidHom.mem_ker.mp mem))
  · intro h
    apply top_unique
    intro x _
    refine QuotientGroup.induction_on x ?_
    intro g
    change (QuotientGroup.mk (GeneralLinearGroup.det g) : Fˣ ⧸ nth F n) = 1
    exact (QuotientGroup.eq_one_iff _).mpr (h _)

lemma finiteLiteral [Finite F] :
    specialCosets F n = imageCosets F n ↔ Nat.card F - 1 ∣ n := by
  rw [literal,centers_equal,←Nat.gcd_eq_right_iff_dvd,←Nat.card_units,
    ←(roots (G := Fˣ) n).2]
  constructor
  · intro h
    have eq : (powMonoidHom n : Fˣ →* Fˣ).ker = ⊤ :=
      top_unique (fun x _ => h x)
    rw [eq,card_top]
  · intro h a
    have eq := Subgroup.eq_top_of_card_eq _ h
    change a ∈ (powMonoidHom n : Fˣ →* Fˣ).ker
    rw [eq]
    exact mem_top _

lemma finiteIndex [Finite F] (hn : 1 ≤ n) :
    (img F n).index = n.gcd (Nat.card F - 1) := by
  rw [Subgroup.index_eq_card,Nat.card_congr (quotientIso F n hn).toEquiv,
    ←Subgroup.index_eq_card,Subgroup.index_range,(roots (G := Fˣ) n).2,Nat.card_units]

theorem certificate (hn : 1 ≤ n) :
    (res F n).ker = center (S F n) ∧
    (∃ e : PSL F n ≃* img F n, ∀ s : S F n, (e (QuotientGroup.mk s)).val = piG F n (toGL s)) ∧
    (∀ g : G F n, piG F n g ∈ img F n ↔ ∃ s : S F n, ∃ z ∈ Z F n, toGL s * z = g) ∧
    (specialCosets F n = imageCosets F n ↔ SZ F n = Z F n) ∧
    (SZ F n = Z F n ↔ ∀ a : Fˣ, a^n = 1) ∧
    (SZ F n ≠ Z F n → Disjoint (specialCosets F n) (Set.range (coset F n (Z F n)))) ∧
    (img F n).Normal ∧
    (∃ e : (PGL F n ⧸ img F n) ≃* (Fˣ ⧸ nth F n), ∀ g : G F n,
      e (QuotientGroup.mk (piG F n g)) = QuotientGroup.mk (GeneralLinearGroup.det g)) ∧
    (img F n = ⊤ ↔ ∀ a : Fˣ, ∃ c : Fˣ, c^n = a) ∧
    (Finite F → (specialCosets F n = imageCosets F n ↔ Nat.card F - 1 ∣ n) ∧
      (img F n).index = n.gcd (Nat.card F - 1)) :=
  ⟨kernel F n hn,⟨identify F n hn,identify_mk F n hn⟩,image_criterion F n,literal F n,
    centers_equal F n,disjointCosets F n,normal F n,⟨quotientIso F n hn,fun _ => rfl⟩,
    whole F n hn,fun _ => ⟨finiteLiteral F n,finiteIndex F n hn⟩⟩

end
end Arche.Lessons.Astra.LinearCentresAndProjectiveGroups1.Det
