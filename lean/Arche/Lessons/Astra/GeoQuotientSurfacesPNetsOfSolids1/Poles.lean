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

#check conj_pow
#check MulAction.orbitRel_apply
#check MulAction.mem_orbit_iff
#check MulAction.orbitRel.Quotient
#check Quotient.out_eq
#check Set.ncard_diff
#check Equiv.sumCompl
#check MulAction.orbit_eq_iff
#check MulAction.orbitRel.Quotient.orbit

