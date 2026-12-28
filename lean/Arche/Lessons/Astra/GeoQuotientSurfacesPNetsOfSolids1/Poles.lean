import Arche.Lessons.Linear.SU2CoversSO3
import Arche.Lessons.Linear.PoleCountingEquation
namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Poles
open Matrix hiding vec
set_option linter.unusedSectionVars false
open Arche.Lessons.Linear SU2CoversSO3 PolesOfRotationGroup
open scoped Quaternion ComplexConjugate
noncomputable section

abbrev V := Fin 3 → ℝ
abbrev W := Fin 2 → ℂ
abbrev SO := specialOrthogonalGroup (Fin 3) ℝ
abbrev Axis := {x : V // x ⬝ᵥ x = 1}
abbrev CP := {L : Submodule ℂ W // Module.finrank ℂ L = 1}
def image (q : Q) (x : Axis) : Axis := ⟨act (pi q) x.val, ((pureStep q).2.1 _).trans x.property⟩
def eig (x : Axis) := Module.End.eigenspace (psi (vec x.val)).mulVecLin Complex.I
lemma in_eig {x : Axis} {v : W} :
    v ∈ eig x ↔ psi (vec x.val) *ᵥ v = Complex.I • v := Module.End.mem_eigenspace_iff

lemma moves (q : Q) (x : Axis) (v : W) :
    psi q.val *ᵥ v ∈ eig (image q x) ↔ v ∈ eig x := by
  have det : (psi q.val).det ≠ 0 := by rw [psi_det, norm_one]; simp
  rw [in_eig, in_eig, ← (Matrix.mulVec_injective_of_det_ne_zero det).eq_iff
    (a := psi (vec x.val) *ᵥ v)]
  change psi (vec ((pi q).val *ᵥ x.val)) *ᵥ _ = _ ↔ _
  rw [pi_apply, mulVec_mulVec, ← psi_mul, mul_assoc (q.val * _),
    (Unitary.mem_iff.mp q.property).1, mul_one, psi_mul, ← mulVec_mulVec, mulVec_smul]

lemma split (x : Axis) (t : ℝ) (v : W) (hv : v ∈ eig x) :
    psi (polar x.val x.property t).val *ᵥ v = Complex.exp (t * Complex.I) • v := by
  change psi (Real.cos t • (1 : Quaternion ℝ) + Real.sin t • vec x.val) *ᵥ v = _
  rw [map_add, map_smul, map_smul, psi_one, add_mulVec, smul_mulVec, smul_mulVec,
    one_mulVec, in_eig.mp hv, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

lemma faithful {q r : Quaternion ℝ} {v : W} (ne : v ≠ 0)
    (e : psi q *ᵥ v = psi r *ᵥ v) : q = r := by
  by_contra hn
  have d : (psi (q-r)).det ≠ 0 := by
    rw [psi_det]
    exact_mod_cast Quaternion.normSq_ne_zero.mpr (sub_ne_zero.mpr hn)
  exact ne (Matrix.eq_zero_of_mulVec_eq_zero d (by rw [map_sub, sub_mulVec, e, sub_self]))

def north : Axis := ⟨![1,0,0], by simp [dotProduct, Fin.sum_univ_succ]⟩

lemma all_axes (x : Axis) : ∃ q : Q, image q north = x := by
  obtain ⟨q,h⟩ := onto (basisAt x.val x.property)
  refine ⟨q, Subtype.ext ?_⟩
  change (pi q).val *ᵥ north.val = x.val
  rw [h, show north.val = Pi.single 0 1 by funext i; fin_cases i <;> simp [north],
    Matrix.mulVec_single_one]
  exact (frame x.val x.property).choose_spec.2

def e : W := ![1,0]
lemma north_iff (v : W) : v ∈ eig north ↔ v 1 = 0 := by
  rw [in_eig]
  constructor
  · intro h
    have j := congrFun h 1
    have k : -Complex.I * v 1 = Complex.I * v 1 := by
      convert j using 1
      · simp [mulVec, dotProduct, psi, vec, north, Fin.sum_univ_succ]
        apply Complex.ext <;> simp
    by_contra hv
    have := mul_right_cancel₀ hv k
    exact absurd (congrArg Complex.im this) (by norm_num)
  · intro h
    funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [mulVec, dotProduct, psi, vec, north, Fin.sum_univ_succ,h]

lemma witness (x : Axis) : ∃ v ∈ eig x, v ≠ 0 := by
  obtain ⟨q,rfl⟩ := all_axes x
  refine ⟨_,(moves q north e).mpr ((north_iff _).mpr rfl),?_⟩
  intro h
  have d : (psi q.val).det ≠ 0 := by rw [psi_det, norm_one]; simp
  have z := Matrix.eq_zero_of_mulVec_eq_zero d h
  simpa [e] using congrFun z 0

lemma dim (x : Axis) : Module.finrank ℂ (eig x) = 1 := by
  obtain ⟨v,hv,ne⟩ := witness x
  have hn : eig x ≠ ⊥ := fun h => ne (by simpa [h] using hv)
  have ht : eig x ≠ ⊤ := by
    obtain ⟨q,rfl⟩ := all_axes x
    intro ht
    have hz := (moves q north ![0,1]).mp (by simp [ht])
    simp [north_iff] at hz
  have upper := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr ht)
  have lower := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hn)
  simp at upper lower
  omega

lemma line_inj {x y : Axis} (h : eig x = eig y) : x = y := by
  obtain ⟨v,hv,ne⟩ := witness x
  have a := in_eig.mp hv
  rw [h] at hv
  have e := faithful ne (a.trans (in_eig.mp hv).symm)
  exact Subtype.ext (by simpa only [part_vec] using congrArg part e)

lemma lift_vector (v : W) (ne : v ≠ 0) : ∃ (q : Q) (t : ℝ), t ≠ 0 ∧
    psi q.val *ᵥ e = t • v := by
  let a : Quaternion ℝ := ⟨(v 0).re,(v 0).im,-(v 1).re,(v 1).im⟩
  have col : psi a *ᵥ e = v := by
    funext i
    fin_cases i <;> apply Complex.ext <;>
      simp [e, a, psi, mulVec, dotProduct, Fin.sum_univ_succ]
  have ha : a ≠ 0 := by intro h; rw [h,map_zero,zero_mulVec] at col; exact ne col.symm
  have pos := lt_of_le_of_ne Quaternion.normSq_nonneg (Quaternion.normSq_ne_zero.mpr ha).symm
  let t := (Real.sqrt (Quaternion.normSq a))⁻¹
  have u : t • a ∈ unitary (Quaternion ℝ) := by
    rw [unit_iff, Quaternion.normSq_smul]
    simp [t, inv_pow, Real.sq_sqrt pos.le, pos.ne']
  refine ⟨⟨_,u⟩, t, by unfold t; positivity, ?_⟩
  change psi (t • a) *ᵥ e = _
  rw [map_smul, smul_mulVec, col]

lemma line_onto (L : CP) : ∃ x, eig x = L.val := by
  have h : L.val ≠ ⊥ := fun h => Nat.one_ne_zero
    (L.property.symm.trans (Submodule.finrank_eq_zero.mpr h))
  obtain ⟨v,hv,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨q,t,ht,col⟩ := lift_vector v ne
  have hn := (moves q north e).mpr ((north_iff _).mpr rfl)
  rw [col, in_eig, mulVec_smul, smul_comm Complex.I t] at hn
  have he := in_eig.mpr ((smul_right_injective W ht) hn)
  refine ⟨image q north, ?_⟩
  have eq {S : Submodule ℂ W} (hs : v ∈ S) (d : Module.finrank ℂ S = 1) : ℂ ∙ v = S :=
    Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr hs)
      ((finrank_span_singleton ne).trans d.symm)
  exact (eq he (dim _)).symm.trans (eq hv L.property)



def opposite (x : Axis) : Axis := ⟨-x.val, by simp [x.property]⟩

lemma onto_vec (q : Q) (w : W) : ∃ v, psi q.val *ᵥ v = w := by
  refine ⟨psi (star q.val) *ᵥ w, ?_⟩
  rw [mulVec_mulVec, ← psi_mul, (Unitary.mem_iff.mp q.property).2,psi_one,one_mulVec]

lemma perp (x : Axis) (w : W) (h : ∀ v ∈ eig x, star v ⬝ᵥ w = 0) : w ∈ eig (opposite x) := by
  obtain ⟨q,rfl⟩ := all_axes x
  obtain ⟨z,rfl⟩ := onto_vec q w
  have hz := h _ ((moves q north e).mpr ((north_iff _).mpr rfl))
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, ← Matrix.star_eq_conjTranspose, ← psi_star,
    ← psi_mul, (Unitary.mem_iff.mp q.property).1, psi_one, vecMul_one] at hz
  have h0 : z 0 = 0 := by simpa [e,dotProduct,Fin.sum_univ_succ] using hz
  have eq : opposite (image q north) = image q (opposite north) := by
    apply Subtype.ext; simp [opposite,image,act,mulVec_neg]
  rw [eq,moves,in_eig]
  funext i
  fin_cases i <;> apply Complex.ext <;>
    simp [mulVec,dotProduct,psi,vec,opposite,north,Fin.sum_univ_succ,h0]

lemma negative_angle (x : Axis) (t : ℝ) :
    polar (opposite x).val (opposite x).property (-t) = polar x.val x.property t := by
  apply Subtype.ext
  simp [polar,opposite]

variable (G : Subgroup Q) [Finite G]
abbrev R := G.map pi
abbrev P := ↥(poles (R G))
def station (x : Axis) : Subgroup Q := G ⊓ (stab (R G) x.val).comap pi
def n (x : Axis) : ℕ := Nat.card (stab (R G) x.val)
def axis (p : P G) : Axis := ⟨p.val, by obtain ⟨_,_,_,h,_⟩ := p.property; exact h⟩
def gen (x : Axis) : Q := polar x.val x.property (Real.pi / n G x)

lemma station_mem (q : Q) (x : Axis) : q ∈ station G x ↔ q ∈ G ∧ image q x = x := by
  constructor
  · intro h
    exact ⟨h.1,Subtype.ext h.2.2⟩
  · rintro ⟨h,he⟩
    exact ⟨h,⟨q,h,rfl⟩,congrArg Subtype.val he⟩

lemma pole_equiv (x : Axis) : x.val ∈ poles (R G) ↔
    ∃ q ∈ G, q ≠ 1 ∧ q ≠ -1 ∧ image q x = x := by
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,ne,_,he⟩
    rw [ne_eq,kernel,not_or] at ne
    exact ⟨q,hq,ne.1,ne.2,Subtype.ext he⟩
  · rintro ⟨q,hq,h₁,h₂,he⟩
    exact ⟨_,⟨q,hq,rfl⟩,by rw [ne_eq,kernel]; tauto,x.property,congrArg Subtype.val he⟩

lemma twice (H : Subgroup Q) (minus : (-1 : Q) ∈ H) :
    Nat.card H = 2 * Nat.card (H.map pi) := by
  let f := pi.comp H.subtype
  let z : H := ⟨-1,minus⟩
  have eq : (f.ker : Set H) = {1,z} := by
    ext x
    change pi x.val = 1 ↔ x = 1 ∨ x = z
    rw [kernel]
    exact or_congr ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩ ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩
  have cc : Nat.card f.ker = 2 := by
    change Nat.card ↥(f.ker : Set H) = 2
    rw [eq,Nat.card_coe_set_eq,Set.ncard_pair]
    exact fun h => ne_neg 1 (congrArg Subtype.val h)
  have rg : f.range = H.map pi := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨x,x.property,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  rw [← Subgroup.card_ker_mul_card_range f, cc, rg]



open MulAction
attribute [local instance] PoleCountingEquation.poleAction PoleCountingEquation.orbitEnum
  PoleCountingEquation.finitePoles
instance finiteStation (x : Axis) : Finite (station G x) :=
  Finite.of_injective (fun a : station G x => (⟨a.val,a.property.1⟩ : G))
    (fun _ _ h => Subtype.ext (congrArg Subtype.val h))

lemma size (minus : (-1 : Q) ∈ G) (x : Axis) :
    Nat.card (station G x) = 2 * n G x := by
  have neg : pi (-1) = 1 := (kernel _).mpr (Or.inr rfl)
  have m : (-1 : Q) ∈ station G x := by
    refine ⟨minus,?_⟩
    change pi (-1) ∈ stab (R G) x.val
    rw [neg]; exact Subgroup.one_mem _
  have eq : (station G x).map pi = stab (R G) x.val := by
    ext y
    constructor
    · rintro ⟨q,hq,rfl⟩; exact hq.2
    · rintro ⟨⟨q,hq,rfl⟩,he⟩
      exact ⟨q,⟨hq,⟨q,hq,rfl⟩,he⟩,rfl⟩
  rw [twice _ m,eq]; rfl

lemma two (p : P G) : 2 ≤ n G (axis G p) :=
  ((polesOfRotationGroup (R G)).2.2.2.1 _ (axis G p).property).2.2.1.mp p.property

lemma eigenpower (q : Q) (v : W) (z : ℂ) (h : psi q.val *ᵥ v = z • v) (m : ℕ) :
    psi (q^m : Q).val *ᵥ v = z^m • v := by
  induction m with
  | zero => rw [pow_zero,pow_zero,one_smul]; change psi 1 *ᵥ v = v; rw [psi_one,one_mulVec]
  | succ m ih =>
    rw [pow_succ]
    change psi ((q^m : Q).val * q.val) *ᵥ v = _
    rw [psi_mul, ← mulVec_mulVec,h,mulVec_smul,ih,smul_smul,pow_succ',]

def root (k : ℕ) := Complex.exp (((Real.pi / k : ℝ) : ℂ) * Complex.I)
lemma primitive (k : ℕ) (hk : 2 ≤ k) : IsPrimitiveRoot (root k) (2*k) := by
  convert Complex.isPrimitiveRoot_exp (2*k) (by omega) using 2
  push_cast
  field_simp

lemma genHalf (x : Axis) (h : 2 ≤ n G x) : gen G x ^ n G x = -1 := by
  have e := polar_pow x.val x.property (Real.pi / n G x) (↑(n G x))
  rw [zpow_natCast, Int.cast_natCast, mul_div_cancel₀ _ (by positivity : (n G x : ℝ) ≠ 0)] at e
  refine e.trans (Subtype.ext ?_)
  simp [polar]

lemma genOrd (x : Axis) (h : 2 ≤ n G x) : orderOf (gen G x) = 2 * n G x := by
  have pow : gen G x ^ (2*n G x) = 1 := by
    rw [mul_comm,pow_mul,genHalf G x h]
    simp
  apply Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr pow)
  obtain ⟨v,hv,ne⟩ := witness x
  have e := eigenpower (gen G x) v (root (n G x)) (split x _ _ hv) (orderOf (gen G x))
  rw [pow_orderOf_eq_one] at e
  change psi 1 *ᵥ v = _ at e
  rw [psi_one,one_mulVec] at e
  apply (primitive (n G x) h).dvd_of_pow_eq_one
  exact (smul_left_injective ℂ ne) (e.symm.trans (one_smul ℂ v).symm)

#check IsPrimitiveRoot.eq_pow_of_pow_eq_one
#check IsOfFinOrder.finite_zpowers
#check Subgroup.finite_zpowers
#check smul_left_injective
#check Submodule.mem_span_singleton
#check Subgroup.mem_zpowers
#check Matrix.mulVec_neg
#check IsCyclic.of_zpowers_eq_top
#check Subgroup.isCyclic_zpowers

