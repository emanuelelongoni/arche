import Mathlib
import Arche.Lessons.Linear.ConjugacyInGL2
import Arche.Lessons.Linear.SplitTorus
import Arche.Lessons.Linear.TwoByTwoNormalForm
import Arche.Lessons.Linear.CentraliserOrdersInGL2

namespace Arche.Lessons.Linear.ElementOrdersInGL2
open Matrix NonsplitTorus SplitTorus
noncomputable section
variable {F : Type*} [Field F] [Fintype F]
local notation "M" => Matrix (Fin 2) (Fin 2) F
local notation "G" => (Matrix (Fin 2) (Fin 2) F)ˣ
local notation "q" => Nat.card F

theorem size : 1 < q := by
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

-- scalar-orders: Mathlib orderOf_dvd_natCard (order-divides-group-order).
omit [Fintype F] in
theorem scalarOrders (a : Fˣ) : orderOf a ∣ q - 1 := by
  simpa only [Nat.card_units] using orderOf_dvd_natCard a

variable (p : ℕ) [CharP F p]
include p in
theorem coprime : p.Coprime (q-1) ∧ p.Coprime (q^2-1) := by
  have hd : p ∣ q := by
    rw [← CharP.cast_eq_zero_iff F, Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero F
  have h := size (F := F)
  exact ⟨Nat.Coprime.of_dvd_left hd ((Nat.coprime_self_sub_right (by omega)).mpr
    (Nat.coprime_one_right _)), Nat.Coprime.of_dvd_left (dvd_pow hd (by decide : 2 ≠ 0))
    ((Nat.coprime_self_sub_right (by nlinarith)).mpr (Nat.coprime_one_right _))⟩

-- case-scalar
omit [Fintype F] in
theorem scalar (g : G) (a : Fˣ) (h : g.val = a.val • (1 : M)) :
    orderOf g = orderOf a ∧ orderOf g ∣ q-1 := by
  have he : orderOf g = orderOf a := by
    rw [orderOf_eq_orderOf_iff]
    intro k
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, h, smul_pow, one_pow, Units.ext_iff, Units.val_pow_eq_pow_val]
    constructor
    · intro e
      simpa using congrArg (fun A : M => A 0 0) e
    · intro e
      change a.val ^ k = (1 : F) at e
      rw [e,one_smul]; rfl
  exact ⟨he, he.symm ▸ scalarOrders a⟩

omit [Fintype F] in
theorem fromPowers (g : G) (d : ℕ) (h : ∀ k : ℕ, g^k = 1 ↔ d ∣ k) : orderOf g = d :=
  Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr ((h d).mpr dvd_rfl))
    ((h _).mp (pow_orderOf_eq_one g))

-- case-two-eigenvalues
omit [Fintype F] in
theorem distinct (g : G) (a b : Fˣ) (hne : a.val ≠ b.val)
    (ht : g.val.trace = a.val+b.val) (hd : g.val.det = a.val*b.val) :
    orderOf g = Nat.lcm (orderOf a) (orderOf b) ∧ orderOf g ∣ q-1 := by
  have ns : ∀ c : F, g.val ≠ c • (1 : M) := by
    intro c hc
    rw [hc] at ht hd
    simp at ht hd
    have e : (a.val-b.val)^2 = 0 := by
      linear_combination -(2*c+a.val+b.val)*ht + 4*hd
    exact hne (sub_eq_zero.mp (sq_eq_zero_iff.mp e))
  let d := diagPair (a,b)
  have dn : ∀ c : F, d.val ≠ c • (1 : M) := by
    intro c hc
    have u := congrArg (fun A : M => A 0 0) hc
    have v := congrArg (fun A : M => A 1 1) hc
    simp [d,diagPair] at u v
    exact hne (u.trans v.symm)
  obtain ⟨n,hn⟩ := TwoByTwoNormalForm.conjugate g d ns dn
    (by simp [ht,d,diagPair]) (by simp [hd,d,diagPair])
  -- Mathlib MulEquiv.orderOf_eq for order-of-conjugate.
  have he : orderOf g = orderOf d := by
    rw [← hn]
    exact ((MulAut.conj n).orderOf_eq g).symm
  have ho : orderOf d = Nat.lcm (orderOf a) (orderOf b) := by
    apply fromPowers
    intro k
    rw [Nat.lcm_dvd_iff, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    change diagPair (a,b) ^ k = 1 ↔ _
    rw [← map_pow, Prod.pow_def]
    constructor
    · intro e
      have u := congrArg (fun A : G => A.val 0 0) e
      have v := congrArg (fun A : G => A.val 1 1) e
      exact ⟨Units.ext (by simpa [diagPair] using u), Units.ext (by simpa [diagPair] using v)⟩
    · rintro ⟨u,v⟩
      rw [u,v]
      exact map_one diagPair
  rw [he,ho]
  exact ⟨rfl,Nat.lcm_dvd (scalarOrders a) (scalarOrders b)⟩

-- square-zero: traceDet is the quoted trace-determinant identity.
omit [Fintype F] in
theorem squareZero (g : G) (a : Fˣ) (ns : ∀ c : F, g.val ≠ c • (1 : M))
    (ht : g.val.trace = 2*a.val) (hd : g.val.det = a.val^2) :
    g.val - a.val • (1 : M) ≠ 0 ∧ (g.val - a.val • (1 : M))^2 = 0 := by
  refine ⟨sub_ne_zero.mpr (ns _),?_⟩
  rw [pow_two,sub_mul,mul_sub,mul_sub,traceDet,ht,hd,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.one_mul,smul_smul,
    ← pow_two, two_mul,add_smul]
  abel

-- power-formula: squareZeroPowerEqOne calls squareZeroPower and multiplies by N.
include p in
theorem repeated (g : G) (a : Fˣ) (ns : ∀ c : F, g.val ≠ c • (1 : M))
    (ht : g.val.trace = 2*a.val) (hd : g.val.det = a.val^2) :
    orderOf g = p * orderOf a ∧ orderOf g ∣ p*(q-1) ∧ ¬ orderOf g ∣ q^2-1 := by
  obtain ⟨hn,hz⟩ := squareZero g a ns ht hd
  obtain ⟨h₁,h₂⟩ := coprime (F := F) p
  have hc := Nat.Coprime.of_dvd_right (scalarOrders a) h₁
  have he : orderOf g = p * orderOf a := by
    apply fromPowers
    intro k
    by_cases hk : k = 0
    · simp [hk]
    have h := ConjugacyInGL2.squareZeroPowerEqOne p _ hz hn _ a.ne_zero k (by omega)
    rw [add_sub_cancel] at h
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,h]
    constructor
    · rintro ⟨e,d⟩
      exact hc.mul_dvd_of_dvd_of_dvd d (orderOf_dvd_iff_pow_eq_one.mpr (Units.ext e))
    · intro d
      exact ⟨congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp
        (dvd_of_mul_left_dvd d)), dvd_of_mul_right_dvd d⟩
  rw [he]
  refine ⟨rfl,Nat.mul_dvd_mul_left _ (scalarOrders a),fun d => ?_⟩
  exact (FiniteField.card F p).choose_spec.1.coprime_iff_not_dvd.mp h₂
    (dvd_of_mul_right_dvd d)

-- Mathlib Polynomial.card_roots': a full list of distinct roots exhausts the roots.
open Polynomial in
theorem exhaust {L I : Type*} [Field L] [Fintype I] (P : L[X])
    (hp : 0 < P.natDegree) (f : I → L) (inj : Function.Injective f)
    (cnt : P.natDegree = Nat.card I) (roots : ∀ i, P.eval (f i) = 0)
    (x : L) (hx : P.eval x = 0) : ∃ i, f i = x := by
  classical
  have nz : P ≠ 0 := ne_of_apply_ne natDegree (by simpa using hp.ne')
  have eq : Finset.univ.image f = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      exact Multiset.mem_toFinset.mpr ((mem_roots nz).mpr (roots i))
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,← Nat.card_eq_fintype_card,← cnt]
      exact P.roots.toFinset_card_le.trans (card_roots' P)
  have h : x ∈ P.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots nz).mpr hx)
  rw [← eq] at h
  simpa using h

def inside (g : G) : K g.val := ⟨g.val, (show ∃ t, pair g.val t = g.val from
  ⟨(0,1), by simp [pair]⟩)⟩

-- case-no-eigenvalue: the centraliser is Kˣ via unitsEquiv.
open Polynomial in
theorem rootless (g : G) (h : NoRoot g.val) :
    orderOf g ∣ q^2-1 ∧ ¬ orderOf g ∣ q-1 := by
  have hc : g ∈ NonsplitTorus.C g.val h := (centraliser _ h _).mpr (inside g).property
  constructor
  · have d := orderOf_dvd_natCard (⟨g,hc⟩ : NonsplitTorus.C g.val h)
    rw [← Subgroup.orderOf_coe, (cyclic _ h).2.1] at d
    exact d
  intro d
  classical
  let : Field (K g.val) := (fieldK _ h).toField
  let i := algebraMap F (K g.val)
  let P : (K g.val)[X] := X^(q-1) - Polynomial.C 1
  have deg : P.natDegree = q-1 := natDegree_X_pow_sub_C _
  have roots (a : Fˣ) : P.eval (i a.val) = 0 := by
    have e : a.val^(q-1) = 1 := congrArg Units.val
      (orderOf_dvd_iff_pow_eq_one.mp (scalarOrders a))
    simp only [P,eval_sub,eval_pow,eval_X,eval_one,← map_pow,e,map_one,sub_self]
  have hg : inside g ^ (q-1) = 1 :=
    Subtype.ext (congrArg Units.val (orderOf_dvd_iff_pow_eq_one.mp d))
  obtain ⟨a,ha⟩ := exhaust P (by rw [deg]; have := size (F := F); omega)
    (fun a : Fˣ => i a.val) (i.injective.comp Units.val_injective)
    (by rw [deg,Nat.card_units]) roots (inside g) (by simp only [P,eval_sub,eval_pow,eval_X,eval_C,hg,sub_self])
  apply (invertibleNotScalar _ h).2 a.val
  rw [← Algebra.algebraMap_eq_smul_one]
  exact congrArg Subtype.val ha.symm

structure Orders (p : ℕ) (g : G) : Prop where
  scalarCase : ∀ a : Fˣ, g.val = a.val • (1 : M) →
    orderOf g = orderOf a ∧ orderOf g ∣ q-1
  splitCase : ∀ a b : Fˣ, a.val ≠ b.val → g.val.trace = a.val+b.val →
    g.val.det = a.val*b.val → orderOf g = Nat.lcm (orderOf a) (orderOf b) ∧ orderOf g ∣ q-1
  repeatedCase : ∀ a : Fˣ, (∀ c : F, g.val ≠ c • (1 : M)) →
    g.val.trace = 2*a.val → g.val.det = a.val^2 →
    orderOf g = p * orderOf a ∧ orderOf g ∣ p*(q-1) ∧ ¬ orderOf g ∣ q^2-1
  rootlessCase : NoRoot g.val → orderOf g ∣ q^2-1 ∧ ¬ orderOf g ∣ q-1
  conjugateOrder : ∀ n : G, orderOf (n*g*n⁻¹) = orderOf g
  bound : orderOf g ∣ q^2-1 ∨ orderOf g ∣ p*(q-1)

-- consequence: a root a supplies b = trace - a, and det ≠ 0 makes both units.
include p in
theorem elementOrders (g : G) : Orders p g := by
  refine ⟨scalar g,distinct g,repeated p g,rootless g,fun n => (MulAut.conj n).orderOf_eq g,?_⟩
  by_cases h : NoRoot g.val
  · exact Or.inl (rootless g h).1
  unfold NoRoot at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  let b := g.val.trace - a
  have ht : g.val.trace = a+b := by unfold b; ring
  have hd : g.val.det = a*b := by unfold b; linear_combination ha
  have nz := ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero
  rw [hd] at nz
  let u := Units.mk0 a (left_ne_zero_of_mul nz)
  let v := Units.mk0 b (right_ne_zero_of_mul nz)
  have both (d : orderOf g ∣ q-1) : orderOf g ∣ q^2-1 ∧ orderOf g ∣ p*(q-1) := by
    rw [(CentraliserOrdersInGL2.factors (F := F)).1]
    exact ⟨dvd_mul_of_dvd_left d _,dvd_mul_of_dvd_right d _⟩
  by_cases e : a = b
  · by_cases ns : ∀ c : F, g.val ≠ c • (1 : M)
    · exact Or.inr (repeated p g u ns (ht.trans (by change a+b = 2*a; rw [← e,two_mul]))
        (hd.trans (by change a*b = a^2; rw [← e,pow_two]))).2.1
    push Not at ns
    obtain ⟨c,hc⟩ := ns
    have cn : c ≠ 0 := by
      intro z
      exact g.ne_zero (by rw [hc,z,zero_smul])
    exact Or.inl (both (scalar g (Units.mk0 c cn) hc).2).1
  exact Or.inl (both (distinct g u v e ht hd).2).1

-- exponent-of-gl2, lcm: Mathlib Monoid.order_dvd_exponent and
-- Monoid.exponent_dvd_of_forall_pow_eq_one give the two universal properties.
theorem lcm (H : Type*) [Group H] :
    (∀ x : H, orderOf x ∣ Monoid.exponent H) ∧
    ∀ m : ℕ, (∀ x : H, orderOf x ∣ m) → Monoid.exponent H ∣ m :=
  ⟨Monoid.order_dvd_exponent, fun _ h => Monoid.exponent_dvd_of_forall_pow_eq_one
    fun x => orderOf_dvd_iff_pow_eq_one.mp (h x)⟩

variable (F) in
include p in
theorem exponentOfGL2 : Monoid.exponent G = p*(q^2-1) ∧
    (∃ x : G, orderOf x = q^2-1) ∧ (∃ x : G, orderOf x = p) ∧
    ¬ ∃ x : G, orderOf x = p*(q^2-1) := by
  obtain ⟨divides,least⟩ := lcm G
  -- upper-bound
  have upper : Monoid.exponent G ∣ p*(q^2-1) := by
    apply least
    intro x
    rcases (elementOrders p x).bound with h|h
    · exact dvd_mul_of_dvd_right h _
    rw [(CentraliserOrdersInGL2.factors (F := F)).1,← mul_assoc]
    exact dvd_mul_of_dvd_left h _
  -- order-q2-1
  have large : ∃ x : G, orderOf x = q^2-1 := by
    obtain ⟨g,h⟩ := existence F
    obtain ⟨_,ho,hc⟩ := cyclic _ h
    obtain ⟨x,hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hc
    exact ⟨x.val,(Subgroup.orderOf_coe x).trans (hx.trans ho)⟩
  -- order-p
  have small : ∃ x : G, orderOf x = p := by
    let u : G := GeneralLinearGroup.mkOfDetNeZero (!![1,1;0,1] : M) (by simp [det_fin_two])
    have ns : ∀ a : F, u.val ≠ a • (1 : M) := by
      intro a h
      change (!![1,1;0,1] : M) = _ at h
      simpa using congrArg (fun A : M => A 0 1) h
    have ht : u.val.trace = 2*(1 : Fˣ).val := by
      change (!![1,1;0,1] : M).trace = _
      simp [trace_fin_two,one_add_one_eq_two]
    have hd : u.val.det = (1 : Fˣ).val^2 := by
      change (!![1,1;0,1] : M).det = _
      simp [det_fin_two]
    exact ⟨u,by simpa using ((elementOrders p u).repeatedCase 1 ns ht hd).1⟩
  -- lower-bound
  have lower : p*(q^2-1) ∣ Monoid.exponent G := by
    obtain ⟨x,hx⟩ := large
    obtain ⟨y,hy⟩ := small
    exact (coprime (F := F) p).2.mul_dvd_of_dvd_of_dvd
      (hy ▸ divides y) (hx ▸ divides x)
  -- exponent
  refine ⟨Nat.dvd_antisymm upper lower,large,small,?_⟩
  -- no-element
  rintro ⟨x,hx⟩
  have hp := (FiniteField.card F p).choose_spec.1.two_le
  have hq := size (F := F)
  have h : q-1 < q^2-1 := by
    have : q < q^2 := by nlinarith
    omega
  have d := (elementOrders p x).bound
  rw [hx] at d
  rcases d with d|d
  · have := Nat.le_of_dvd (by omega) d
    nlinarith [show 0 < q^2-1 by omega]
  · exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_left h (by omega : 0 < p)))
      (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) d)

end
end Arche.Lessons.Linear.ElementOrdersInGL2
