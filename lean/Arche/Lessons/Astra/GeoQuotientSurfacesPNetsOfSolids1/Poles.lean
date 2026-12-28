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
    (fun _ _ h => Subtype.ext (congrArg (fun q : G => q.val) h))
instance finiteImage : Finite (R G) := Finite.of_surjective (fun q : G => (⟨pi q.val,q,q.property,rfl⟩ : R G)) (by rintro ⟨_,q,hq,rfl⟩; exact ⟨⟨q,hq⟩,rfl⟩)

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
  unfold root
  convert Complex.isPrimitiveRoot_exp (2*k) (by omega) using 2
  push_cast
  field_simp

lemma genHalf (x : Axis) (h : 2 ≤ n G x) : gen G x ^ n G x = -1 := by
  have e := polar_pow x.val x.property (Real.pi / n G x) (↑(n G x))
  rw [zpow_natCast, Int.cast_natCast, mul_div_cancel₀ _ (by positivity : (n G x : ℝ) ≠ 0)] at e
  refine e.trans (Subtype.ext ?_)
  simp [polar]
  rfl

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



lemma enumerate (minus : (-1 : Q) ∈ G) (x : Axis) (h : 2 ≤ n G x)
    {q : Q} (hq : q ∈ station G x) : ∃ i < 2*n G x, gen G x ^ i = q := by
  obtain ⟨v,hv,ne⟩ := witness x
  have sp : ℂ ∙ v = eig x := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem ..).mpr hv) ((finrank_span_singleton ne).trans (dim x).symm)
  have he := (moves q x v).mpr hv
  rw [((station_mem G q x).mp hq).2,← sp,Submodule.mem_span_singleton] at he
  obtain ⟨z,hz⟩ := he
  have a : q ^ (2*n G x) = 1 := by
    rw [← size G minus x]
    exact congrArg (fun r : station G x => r.val) (show (⟨q,hq⟩ : station G x) ^ Nat.card (station G x) = 1 from pow_card_eq_one')
  have b := eigenpower q v z hz.symm (2*n G x)
  rw [a] at b
  change psi 1 *ᵥ v = _ at b
  rw [psi_one,one_mulVec] at b
  have c : z ^ (2*n G x) = 1 := (smul_left_injective ℂ ne) (b.symm.trans (one_smul ℂ v).symm)
  have : NeZero (2*n G x) := ⟨by omega⟩
  obtain ⟨i,hi,e⟩ := (primitive _ h).eq_pow_of_pow_eq_one c
  refine ⟨i,hi,Subtype.ext (faithful ne ?_)⟩
  rw [eigenpower (gen G x) v (root (n G x)) (split x _ _ hv),e,hz]

lemma generate (minus : (-1 : Q) ∈ G) (x : Axis) (h : 2 ≤ n G x) :
    station G x = Subgroup.zpowers (gen G x) := by
  have : Finite (Subgroup.zpowers (gen G x)) := IsOfFinOrder.finite_zpowers
    (orderOf_ne_zero_iff.mp (by rw [genOrd G x h];omega))
  apply Subgroup.eq_of_le_of_card_ge _ (by rw [size G minus, Nat.card_zpowers, genOrd G x h])
  intro q hq
  obtain ⟨m,_,rfl⟩ := enumerate G minus x h hq
  exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

lemma belongs (minus : (-1 : Q) ∈ G) (x : Axis) (h : 2 ≤ n G x) : gen G x ∈ G := by
  have hm : gen G x ∈ station G x := by rw [generate G minus x h]; exact Subgroup.mem_zpowers _
  exact hm.1

lemma neg_order (x : Axis) : n G (opposite x) = n G x := by
  unfold n
  exact congrArg (fun S : Subgroup SO => Nat.card S)
    ((polesOfRotationGroup (R G)).2.2.2.1 _ x.property).2.2.2



lemma anglePow (x : Axis) (m : ℕ) :
    gen G x ^ m = polar x.val x.property (m * (Real.pi / n G x)) := by
  simpa only [gen,zpow_natCast,Int.cast_natCast] using polar_pow x.val x.property
    (Real.pi / n G x) (↑m)

lemma neg_gen (x : Axis) : gen G (opposite x) = (gen G x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  unfold gen
  rw [neg_order,← negative_angle x (Real.pi / n G x),polar_mul,add_neg_cancel]
  apply Subtype.ext
  simp [polar]

lemma necentral (x : Axis) (h : 2 ≤ n G x) (m : ℕ) (lo : 0 < m) (hi : m < n G x) :
    gen G x ^ m ≠ 1 ∧ gen G x ^ m ≠ -1 := by
  have unique : ∀ i < 2 * n G x, gen G x ^ m = gen G x ^ i → m = i := by
    intro i hi' he
    apply (pow_injOn_Iio_orderOf (x := gen G x)) _ _ he <;>
      rw [Set.mem_Iio,genOrd G x h] <;> omega
  constructor
  · intro hm
    have := unique 0 (by omega) (by rw [pow_zero,hm])
    omega
  · intro hm
    have := unique (n G x) (by omega) (by rw [genHalf G x h,hm])
    omega

lemma represent (minus : (-1 : Q) ∈ G) (q : Q) (hq : q ∈ G) (ne : q ≠ 1) (ng : q ≠ -1) :
    ∃ (p : P G) (m : ℕ), 0 < m ∧ m < n G (axis G p) ∧ gen G (axis G p) ^ m = q := by
  have hm : pi q ∈ R G := ⟨q,hq,rfl⟩
  have he : pi q ≠ 1 := by rw [ne_eq,kernel];tauto
  obtain ⟨u,_,hu⟩ := (polesOfRotationGroup (R G)).2.1.1 _ hm he
  have h : u ∈ fixed (pi q) := by rw [hu];simp
  let p : P G := ⟨u,_,hm,he,h⟩
  let x := axis G p
  have hx : 2 ≤ n G x := two G p
  have hs : q ∈ station G x := (station_mem G q x).mpr ⟨hq,Subtype.ext h.2⟩
  obtain ⟨i,hi,e⟩ := enumerate G minus x hx hs
  have hn : i ≠ 0 := by rintro rfl; rw [pow_zero] at e; exact ne e.symm
  have hd : i ≠ n G x := by intro d; rw [d,genHalf G x hx] at e; exact ng e.symm
  by_cases lt : i < n G x
  · exact ⟨p,i,by omega,lt,e⟩
  have hop : -u ∈ poles (R G) := (polesOfRotationGroup (R G)).2.1.2.2.2 u p.property
  refine ⟨⟨-u,hop⟩,2*n G x-i,by omega,?_,?_⟩
  · change _ < n G (opposite x)
    rw [neg_order];omega
  · change gen G (opposite x) ^ _ = _
    rw [neg_gen,inv_pow, inv_eq_iff_mul_eq_one, ← e, ← pow_add,Nat.sub_add_cancel hi.le,
      ← genOrd G x hx, pow_orderOf_eq_one]

lemma acute (t : ℕ) (m : ℕ) (lo : 0 < m) (hi : m < t) :
    0 < (m : ℝ) * (Real.pi/t) ∧ (m : ℝ) * (Real.pi/t) < Real.pi := by
  have ht : 0 < (t : ℝ) := by exact_mod_cast lo.trans hi
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc, div_lt_iff₀ ht, mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hi) Real.pi_pos

lemma unique_rep (x y : Axis) (i j : ℕ) (li : 0 < i) (ui : i < n G x)
    (lj : 0 < j) (uj : j < n G y) (e : gen G x ^ i = gen G y ^ j) : x = y ∧ i = j := by
  have a := acute _ _ li ui
  have b := acute _ _ lj uj
  have angle := e
  rw [anglePow,anglePow] at angle
  have c := congrArg (fun q : Q => q.val.re) angle
  simp [polar,vec] at c
  have hs := Real.strictAntiOn_cos.injOn ⟨a.1.le,a.2.le⟩ ⟨b.1.le,b.2.le⟩ c
  rw [hs] at angle
  have v := congrArg Subtype.val angle
  change Real.cos _ • (1 : Quaternion ℝ) + Real.sin _ • vec x.val =
    Real.cos _ • (1 : Quaternion ℝ) + Real.sin _ • vec y.val at v
  have eq := smul_right_injective (Quaternion ℝ) (Real.sin_pos_of_pos_of_lt_pi b.1 b.2).ne'
    (add_left_cancel v)
  have ex : x = y := Subtype.ext (by simpa only [part_vec] using congrArg part eq)
  subst y
  refine ⟨rfl, ?_⟩
  apply (pow_injOn_Iio_orderOf (x := gen G x)) _ _ e <;>
    rw [Set.mem_Iio,genOrd G x (by omega)] <;> omega



abbrev Orbs := orbitRel.Quotient (R G) (P G)

lemma ord (p : P G) : n G (axis G p) = Nat.card (stabilizer (R G) p) := by
  let e : stabilizer (R G) p ≃ stab (R G) p.val :=
    { toFun := fun a => ⟨a.val.val, a.val.property,
        congrArg Subtype.val (show a.val • p = p from a.property)⟩
      invFun := fun a => ⟨⟨a.val, a.property.1⟩, Subtype.ext a.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).symm

lemma invariant (p r : P G) (he : r ∈ orbit (R G) p) :
    n G (axis G p) = n G (axis G r) := by
  obtain ⟨q,hq⟩ := he
  rw [ord,ord]
  exact Nat.card_congr (stabilizerEquivStabilizer hq.symm).toEquiv

lemma orbitSize (p : P G) : Nat.card (orbit (R G) p) * n G (axis G p) = Nat.card (R G) := by
  rw [ord,← Nat.card_prod]
  exact Nat.card_congr (orbitProdStabilizerEquivGroup (R G) p)

lemma transported (p r : P G) : r ∈ orbit (R G) p ↔
    ∃ q ∈ G, image q (axis G p) = axis G r := by
  constructor
  · rintro ⟨⟨_,q,hq,rfl⟩,rfl⟩
    exact ⟨q,hq,rfl⟩
  · rintro ⟨q,hq,e⟩
    exact ⟨⟨_,q,hq,rfl⟩,Subtype.ext (congrArg (fun x : Axis => x.val) e)⟩

lemma conjugate_gen (p r : P G) (q : Q) (hq : q ∈ G)
    (e : image q (axis G p) = axis G r) :
    q * gen G (axis G p) * q⁻¹ = gen G (axis G r) := by
  have hn := invariant G p r ((transported G p r).mpr ⟨q,hq,e⟩)
  obtain ⟨v,hv,ne⟩ := witness (axis G p)
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  apply faithful ne
  change psi (q.val * (gen G (axis G p)).val) *ᵥ v =
    psi ((gen G (axis G r)).val * q.val) *ᵥ v
  have he := (moves q _ _).mpr hv
  rw [e] at he
  rw [psi_mul,psi_mul,← mulVec_mulVec,← mulVec_mulVec]
  unfold gen
  rw [split _ _ _ hv, split _ _ _ he,mulVec_smul,hn]

def el (minus : (-1 : Q) ∈ G) (p : P G) (i : ℕ) : G :=
  ⟨gen G (axis G p) ^ i, G.pow_mem (belongs G minus _ (two G p)) i⟩

lemma classes (minus : (-1 : Q) ∈ G) (p r : P G) (i j : ℕ)
    (hi : 0 < i) (hi' : i < n G (axis G p)) (hj : 0 < j) (hj' : j < n G (axis G r)) :
    IsConj (el G minus p i) (el G minus r j) ↔ r ∈ orbit (R G) p ∧ i = j := by
  rw [isConj_iff]
  constructor
  · rintro ⟨q,hq⟩
    let s : P G := (⟨_,q.val,q.property,rfl⟩ : R G) • p
    have hs : s ∈ orbit (R G) p := ⟨_,rfl⟩
    have e : gen G (axis G s) ^ i = gen G (axis G r) ^ j := by
      rw [← conjugate_gen G p s q.val q.property rfl,conj_pow]
      exact congrArg (fun g : G => g.val) hq
    have h := unique_rep G _ _ i j hi (by rw [← invariant G p s hs];exact hi') hj hj' e
    have eq : s = r := Subtype.ext (congrArg (fun a : Axis => a.val) h.1)
    exact ⟨eq ▸ hs,h.2⟩
  · rintro ⟨h,rfl⟩
    obtain ⟨q,hq,e⟩ := (transported G _ _).mp h
    refine ⟨⟨q,hq⟩,Subtype.ext ?_⟩
    change q * gen G (axis G p)^i * q⁻¹ = gen G (axis G r)^i
    rw [← conj_pow,conjugate_gen G p r q hq e]



abbrev depth (o : Orbs G) := n G (axis G o.out)
abbrev Steps (o : Orbs G) := Fin (depth G o - 1)
def minusG (minus : (-1 : Q) ∈ G) : G := ⟨-1,minus⟩

lemma one_other (minus : (-1 : Q) ∈ G) : (1 : G) ≠ minusG G minus :=
  fun e => ne_neg 1 (congrArg (fun q : G => q.val) e)

lemma central_singletons (minus : (-1 : Q) ∈ G) (a : G)
    (h : a = 1 ∨ a = minusG G minus) (b : G) : IsConj a b ↔ a = b := by
  rw [isConj_iff]
  refine ⟨?_,fun e => ⟨1,by simp [e]⟩⟩
  rintro ⟨r,rfl⟩
  rcases h with rfl|rfl
  · simp
  · apply Subtype.ext
    change (-1 : Q) = r.val * -1 * r.val⁻¹
    simp

lemma count_two {A : Type} [Finite A] {a b : A} (h : a ≠ b) :
    Nat.card A = 2 + Nat.card {x : A // x ≠ a ∧ x ≠ b} := by
  classical
  have hc : Nat.card {x : A // x = a ∨ x = b} = 2 := by
    change Nat.card ↥({a,b} : Set A) = 2
    exact Nat.card_coe_set_eq _ |>.trans (Set.ncard_pair h)
  have he := Nat.card_congr (Equiv.sumCompl (fun x : A => x = a ∨ x = b))
  rw [Nat.card_sum,hc] at he
  simpa only [not_or] using he.symm

lemma own (o : Orbs G) (p : P G) :
    p ∈ orbit (R G) o.out ↔ Quotient.mk (orbitRel (R G) (P G)) p = o := by
  rw [← orbitRel_apply, ← Quotient.eq, Quotient.out_eq]

lemma index_inj {o o' : Orbs G} {i : Steps G o} {j : Steps G o'}
    (h : o'.out ∈ orbit (R G) o.out) (e : i.val + 1 = j.val + 1) :
    (⟨o,i⟩ : Σ r : Orbs G, Steps G r) = ⟨o',j⟩ := by
  have eq := (own G _ _).mp h
  rw [Quotient.out_eq] at eq
  subst o'
  exact congrArg (Sigma.mk o) (Fin.ext (Nat.succ.inj e))

lemma class_card (minus : (-1 : Q) ∈ G) :
    Nat.card (ConjClasses G) = 2 + ∑ o : Orbs G, (depth G o - 1) := by
  let a := ConjClasses.mk (1 : G)
  let b := ConjClasses.mk (minusG G minus)
  have h : a ≠ b := by
    intro he
    exact one_other G minus ((central_singletons G minus 1 (.inl rfl) _).mp
      (ConjClasses.mk_eq_mk_iff_isConj.mp he))
  let M := {x : ConjClasses G // x ≠ a ∧ x ≠ b}
  let f : (Σ o : Orbs G, Steps G o) → M := fun ⟨o,i⟩ =>
    ⟨ConjClasses.mk (el G minus o.out (i.val+1)), by
      have nc := necentral G _ (two G o.out) (i.val+1) (by omega)
        (by have hi : i.val < n G (axis G o.out) - 1 := i.isLt; omega)
      constructor
      · intro hh
        have eq := (central_singletons G minus 1 (.inl rfl) _).mp
          (ConjClasses.mk_eq_mk_iff_isConj.mp hh.symm)
        exact nc.1 (congrArg (fun q : G => q.val) eq.symm)
      · intro hh
        have eq := (central_singletons G minus _ (.inr rfl) _).mp
          (ConjClasses.mk_eq_mk_iff_isConj.mp hh.symm)
        exact nc.2 (congrArg (fun q : G => q.val) eq.symm)⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨o,i⟩ ⟨r,j⟩ e
      have hi : i.val < n G (axis G o.out) - 1 := i.isLt
      have hj : j.val < n G (axis G r.out) - 1 := j.isLt
      have eq := (classes G minus o.out r.out (i.val+1) (j.val+1) (by omega)
        (by omega) (by omega) (by omega)).mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val e))
      exact index_inj G eq.1 eq.2
    · rintro ⟨c,h₁,h₂⟩
      obtain ⟨q,rfl⟩ := ConjClasses.mk_surjective c
      have ne : q.val ≠ 1 := fun e => h₁ (congrArg ConjClasses.mk (show q = 1 from Subtype.ext e))
      have ng : q.val ≠ -1 := fun e => h₂ (congrArg ConjClasses.mk (show q = minusG G minus from Subtype.ext e))
      obtain ⟨p,m,lo,hi,eq⟩ := represent G minus q q.property ne ng
      let o : Orbs G := Quotient.mk _ p
      have ho : p ∈ orbit (R G) o.out := (own G o p).mpr rfl
      have hd : m < depth G o := by unfold depth; rw [invariant G o.out p ho]; exact hi
      let i : Steps G o := ⟨m-1,by omega⟩
      have e : i.val + 1 = m := Nat.sub_add_cancel lo
      refine ⟨⟨o,i⟩,Subtype.ext ?_⟩
      change ConjClasses.mk (el G minus o.out (i.val+1)) = ConjClasses.mk q
      rw [e,← show el G minus p m = q from Subtype.ext eq,ConjClasses.mk_eq_mk_iff_isConj]
      exact (classes G minus o.out p m m lo hd lo hi).mpr ⟨ho,rfl⟩
  rw [count_two h,← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sigma]
  simp [Steps]


lemma elem_card (minus : (-1 : Q) ∈ G) :
    Nat.card G = 2 + ∑ o : Orbs G, Nat.card (orbit (R G) o.out) * (depth G o - 1) := by
  let M := {q : G // q ≠ 1 ∧ q ≠ minusG G minus}
  let f : (Σ o : Orbs G, ↥(orbit (R G) o.out) × Steps G o) → M :=
    fun ⟨o,p,i⟩ => ⟨el G minus p.val (i.val+1),by
      have hi : i.val < n G (axis G o.out) - 1 := i.isLt
      rw [invariant G o.out p p.property] at hi
      have nc := necentral G _ (two G p) (i.val+1) (by omega) (by omega)
      exact ⟨fun h => nc.1 (congrArg (fun q : G => q.val) h),
        fun h => nc.2 (congrArg (fun q : G => q.val) h)⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨o,p,i⟩ ⟨r,s,j⟩ e
      have hi : i.val < n G (axis G o.out) - 1 := i.isLt
      have hj : j.val < n G (axis G r.out) - 1 := j.isLt
      rw [invariant G o.out p p.property] at hi
      rw [invariant G r.out s s.property] at hj
      have eq := unique_rep G (axis G p) (axis G s) (i.val+1) (j.val+1)
        (by omega) (by omega) (by omega) (by omega) (congrArg (fun q : M => q.val.val) e)
      have same : p.val = s.val := Subtype.ext (congrArg (fun x : Axis => x.val) eq.1)
      have a := (own G _ _).mp p.property
      rw [same,(own G _ _).mp s.property] at a
      subst r
      exact congrArg (Sigma.mk o) (Prod.ext (Subtype.ext same) (Fin.ext (Nat.succ.inj eq.2)))
    · rintro ⟨q,h₁,h₂⟩
      obtain ⟨p,m,lo,hi,eq⟩ := represent G minus q q.property (fun e => h₁ (Subtype.ext e))
        (fun e => h₂ (Subtype.ext e))
      let o : Orbs G := Quotient.mk _ p
      have ho : p ∈ orbit (R G) o.out := (own G o p).mpr rfl
      have hd : m < depth G o := by unfold depth; rw [invariant G o.out p ho]; exact hi
      let i : Steps G o := ⟨m-1,by omega⟩
      refine ⟨⟨o,⟨p,ho⟩,i⟩,Subtype.ext (Subtype.ext ?_)⟩
      change gen G (axis G p) ^ (i.val+1) = q.val
      rw [show i.val + 1 = m from Nat.sub_add_cancel lo,eq]
  rw [count_two (one_other G minus),← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_sigma]
  simp [Nat.card_prod,Steps]

lemma pole_eq (minus : (-1 : Q) ∈ G) :
    (∑ o : Orbs G, PoleCountingEquation.term (depth G o)) =
      2 - 2 / (Nat.card (R G) : ℚ) := by
  have pos : (0 : ℚ) < Nat.card (R G) := by exact_mod_cast (Nat.card_pos (α := R G))
  have cnt := elem_card G minus
  rw [twice _ minus] at cnt
  have c := congrArg (Nat.cast : ℕ → ℚ) cnt
  push_cast at c
  apply mul_right_cancel₀ pos.ne'
  rw [Finset.sum_mul,sub_mul,div_mul_cancel₀ _ pos.ne']
  have aux (o : Orbs G) : PoleCountingEquation.term (depth G o) * (Nat.card (R G) : ℚ) =
      Nat.card (orbit (R G) o.out) * ((↑(depth G o - 1) : ℚ)) := by
    have d : 2 ≤ depth G o := two G o.out
    have e : (Nat.card (R G) : ℚ) = Nat.card (orbit (R G) o.out) * (depth G o : ℚ) := by
      exact_mod_cast (orbitSize G o.out).symm
    rw [PoleCountingEquation.term,e,Nat.cast_sub (by omega : 1 ≤ depth G o)]
    push_cast
    field_simp
  simp_rw [aux]
  linarith



def ordered := (Finset.univ.val.map (depth G)).sort (· ≤ ·)

lemma mem_ordered (k : ℕ) : k ∈ ordered G ↔ ∃ o, depth G o = k := by
  simp [ordered,Multiset.mem_sort]

abbrev N := Nat.card (R G)

lemma order_bounds (o : Orbs G) : 2 ≤ depth G o ∧ depth G o ≤ N G := by
  have pos : 0 < N G := Nat.card_pos
  exact ⟨two G o.out,Nat.le_of_dvd pos ⟨_,(orbitSize G o.out).symm.trans (mul_comm _ _)⟩⟩

lemma trivial_case (h : N G = 1) : ordered G = [] := by
  by_contra hn
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hn
  obtain ⟨o,rfl⟩ := (mem_ordered G i).mp hi
  have := order_bounds G o
  omega

lemma solve (minus : (-1 : Q) ∈ G) (h : 2 ≤ N G) :
    PoleCountingEquation.Row (N G) (ordered G) := by
  have eq : ((ordered G).map PoleCountingEquation.term).sum = 2 - 2 / (N G : ℚ) := by
    refine Eq.trans ?_ (pole_eq G minus)
    rw [← Multiset.sum_coe,← Multiset.map_coe,ordered,Multiset.sort_eq,Multiset.map_map,
      Finset.sum_map_val]
    rfl
  refine PoleCountingEquation.solve _ h _ ?_ (Multiset.pairwise_sort _ _) ?_ eq
  · intro hn
    rw [hn] at eq
    simp only [List.map_nil,List.sum_nil] at eq
    have lo : (2 : ℚ) ≤ N G := by exact_mod_cast h
    have bound : 2 / (N G : ℚ) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    linarith
  · intro i hi
    obtain ⟨o,rfl⟩ := (mem_ordered G i).mp hi
    exact order_bounds G o

lemma two_orbits (minus : (-1 : Q) ∈ G) (h : ordered G = [N G,N G]) : IsCyclic G := by
  obtain ⟨o,ho⟩ := (mem_ordered G (N G)).mp (by simp [h])
  have eq : station G (axis G o.out) = G := by
    apply Subgroup.eq_of_le_of_card_ge inf_le_left
    change Nat.card G ≤ Nat.card (station G (axis G o.out))
    rw [size _ minus, twice _ minus]
    exact le_of_eq (congrArg (2*·) ho.symm)
  have he : G = Subgroup.zpowers (gen G (axis G o.out)) :=
    eq.symm.trans (generate G minus _ (two G o.out))
  exact he.symm ▸ (Subgroup.isCyclic_zpowers _)

def Generator (x : Axis) (q : Q) : Prop :=
  station G x = Subgroup.zpowers q ∧
  (∀ v ∈ eig x, psi q.val *ᵥ v = root (n G x) • v) ∧
  (∀ w : W, (∀ v ∈ eig x, star v ⬝ᵥ w = 0) →
      psi q.val *ᵥ w = Complex.exp ((-(Real.pi / n G x : ℝ) : ℝ) * Complex.I) • w)

lemma generator (minus : (-1 : Q) ∈ G) (p : P G) :
    ∃! q, Generator G (axis G p) q := by
  let x := axis G p
  let t := Real.pi / n G x
  refine ⟨gen G x,⟨generate G minus _ (two G p), split x t,?_⟩,?_⟩
  · intro w hw
    have e := split (opposite x) (-t) w (perp x w hw)
    rw [negative_angle] at e
    exact e
  · intro q hq
    obtain ⟨v,hv,hne⟩ := witness x
    exact Subtype.ext (faithful hne ((hq.2.1 v hv).trans (split x t v hv).symm))

lemma positive (p : P G) (m : ℕ) (lo : 0 < m) (hi : m < n G (axis G p)) :
    ∃ z : ℂ, 0 < z.im ∧ ∀ v ∈ eig (axis G p),
      psi ((gen G (axis G p))^m : Q).val *ᵥ v = z • v := by
  let t : ℝ := m * (Real.pi / n G (axis G p))
  rw [anglePow]
  refine ⟨_,?_,split (axis G p) t⟩
  have h := acute _ _ lo hi
  simpa [Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos] using
    (show 0 < Real.sin t from Real.sin_pos_of_pos_of_lt_pi h.1 h.2)



/-- The projective point of a unit axis, in the unit quaternion model of SU(2). -/
def point (x : Axis) : CP := ⟨eig x,dim x⟩

lemma move_iff (q : Q) (x y : Axis) :
    image q x = y ↔ ∀ v, psi q.val *ᵥ v ∈ eig y ↔ v ∈ eig x := by
  constructor
  · rintro rfl; exact moves q x
  · intro h
    apply line_inj
    ext w
    obtain ⟨v,rfl⟩ := onto_vec q w
    exact (moves q x v).trans (h v).symm

lemma poles_bij : Function.Bijective point := by
  refine ⟨fun _ _ h => line_inj (congrArg (fun L : CP => L.val) h),?_⟩
  intro L
  obtain ⟨x,hx⟩ := line_onto L
  exact ⟨x,Subtype.ext hx⟩

/-- Part (a), with the stabilizer order and its uniquely specified generator. -/
def OnePole : Prop :=
  ∀ p : P G, let x := axis G p
    2 ≤ n G x ∧ Nat.card (station G x) = 2 * n G x ∧
    IsCyclic (station G x) ∧ Generator G x (gen G x) ∧
    (∃! q, Generator G x q) ∧ gen G x ^ n G x = -1 ∧ gen G x ∈ G ∧
    (∀ r ∈ orbit (R G) p, n G x = n G (axis G r)) ∧
    Nat.card (orbit (R G) p) = N G / n G x

lemma a (minus : (-1 : Q) ∈ G) : OnePole G := by
  intro p
  have eq := generate G minus _ (two G p)
  refine ⟨two G p,size G minus _,?_,?_,generator G minus p,genHalf G _ (two G p),
    belongs G minus _ (two G p),invariant G p,?_⟩
  · rw [eq]; exact Subgroup.isCyclic_zpowers _
  · let x := axis G p
    refine ⟨eq,split x _,?_⟩
    intro w hw
    have e := split (opposite x) (-(Real.pi/n G x)) w (perp x w hw)
    rw [negative_angle] at e
    exact e
  · exact (Nat.div_eq_of_eq_mul_left (by have := two G p; omega) (orbitSize G p).symm).symm

/-- Part (b). Positive imaginary part labels the selected half of each cyclic group. -/
def EachElement : Prop :=
  (∀ q ∈ G, q ≠ 1 → q ≠ -1 →
    ∃! t : P G × ℕ, 0 < t.2 ∧ t.2 < n G (axis G t.1) ∧ gen G (axis G t.1)^t.2 = q) ∧
  ∀ p : P G, ∀ m : ℕ, 0 < m → m < n G (axis G p) →
    gen G (axis G p) ^ m ≠ 1 ∧ gen G (axis G p) ^ m ≠ -1 ∧
    ∃ z : ℂ, 0 < z.im ∧ ∀ v ∈ eig (axis G p),
      psi ((gen G (axis G p))^m : Q).val *ᵥ v = z • v

lemma b (minus : (-1 : Q) ∈ G) : EachElement G := by
  refine ⟨?_,fun p m lo hi => ⟨(necentral G _ (two G p) m lo hi).1,
    (necentral G _ (two G p) m lo hi).2, positive G p m lo hi⟩⟩
  intro q hq h1 h2
  obtain ⟨p,m,lo,hi,eq⟩ := represent G minus q hq h1 h2
  refine ⟨(p,m),⟨lo,hi,eq⟩,?_⟩
  rintro ⟨r,j⟩ ⟨lj,uj,e⟩
  have h := unique_rep G (axis G r) (axis G p) j m lj uj lo hi (e.trans eq.symm)
  exact Prod.ext (Subtype.ext (congrArg (fun x : Axis => x.val) h.1)) h.2

/-- Part (c). Ordered includes every orbit once, retaining repetitions. -/
def Arithmetic : Prop :=
  (N G = 1 → ordered G = []) ∧
  (2 ≤ N G → (∑ o : Orbs G, PoleCountingEquation.term (depth G o)) =
      2 - 2 / (N G : ℚ) ∧ PoleCountingEquation.Row (N G) (ordered G)) ∧
  (ordered G = [N G,N G] → IsCyclic G)

/-- Part (d). Each listed power stands for a conjugacy class, with equality
precisely when both its exponent and the pole orbit are unchanged. -/
def ClassFacts (minus : (-1 : Q) ∈ G) : Prop :=
  (∀ a : G, a = 1 ∨ a = minusG G minus → ∀ b : G, IsConj a b ↔ a = b) ∧
  (∀ p r : P G, ∀ i j : ℕ, 0 < i → i < n G (axis G p) → 0 < j → j < n G (axis G r) →
    (IsConj (el G minus p i) (el G minus r j) ↔ r ∈ orbit (R G) p ∧ i = j)) ∧
  Nat.card (ConjClasses G) = 2 + ∑ o : Orbs G, (depth G o - 1)

/-- Part (e). The group of matrices is expressed through the isomorphism
su2. The pole space is parametrised by the rotation poles via point. -/
def Geometry : Prop :=
  (∀ q : Q, (su2 q).val = psi q.val) ∧ (su2 (-1)).val = -1 ∧
  Function.Surjective pi ∧ (∀ q : Q, pi q = 1 ↔ q = 1 ∨ q = -1) ∧
  Nat.card G = 2 * N G ∧
  Function.Bijective point ∧
  (∀ (q : Q) (x y : Axis),
    image q x = y ↔ ∀ v, psi q.val *ᵥ v ∈ (point y).val ↔ v ∈ (point x).val) ∧
  (∀ x : Axis, x.val ∈ poles (R G) ↔ ∃ q ∈ G, q ≠ 1 ∧ q ≠ -1 ∧ image q x = x) ∧
  (∀ q : Q, ∀ x : Axis, q ∈ station G x ↔ q ∈ G ∧ image q x = x) ∧
  (∀ p r : P G, r ∈ orbit (R G) p ↔ ∃ q ∈ G, image q (axis G p) = axis G r) ∧
  (∀ p : P G, n G (axis G p) = Nat.card (stabilizer (R G) p)) ∧
  ∀ p : P G, let x := axis G p
    pi (gen G x) = rho x.val x.property (2*Real.pi/n G x)

lemma geometry (minus : (-1 : Q) ∈ G) : Geometry G := by
  refine ⟨fun _ => rfl,?_,onto,kernel,twice _ minus,poles_bij,move_iff,pole_equiv G,
    station_mem G,transported G,ord G,?_⟩
  · change psi (-1) = -1
    rw [map_neg,psi_one]
  · intro p
    dsimp only [gen]
    rw [pi_polar,mul_div_assoc]

/-- All five conclusions for arbitrary finite subgroups of SU(2), written
using the unit quaternion isomorphism. -/
theorem certificate (minus : (-1 : Q) ∈ G) :
    OnePole G ∧ EachElement G ∧ Arithmetic G ∧ ClassFacts G minus ∧ Geometry G :=
  ⟨a G minus, b G minus, ⟨trivial_case G,fun h => ⟨pole_eq G minus,solve G minus h⟩,
    two_orbits G minus⟩,⟨central_singletons G minus,classes G minus,class_card G minus⟩,
    geometry G minus⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Poles

