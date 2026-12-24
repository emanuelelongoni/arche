import Mathlib
import Arche.Lessons.Reciprocity.Spheres

namespace Arche.Lessons.Reciprocity.SphereProofs
open Finset Spheres
variable {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]

def r (t : ZMod p) : ℤ := ∑ x : ZMod p, if x^2 = t then 1 else 0

lemma inverseRoots (h : p ≠ 2) (a : ℤ) (ha : (a : ZMod p) ≠ 0) :
    r (a : ZMod p)⁻¹ = legendreSym p a + 1 := by
  rw [← roots h]
  refine Fintype.sum_equiv (Equiv.mulRight₀ (a : ZMod p) ha) _ _ fun x => ?_
  have e : (x*a)^2 = (a : ZMod p) ↔ x^2 = (a : ZMod p)⁻¹ := by
    rw [mul_pow, sq (a : ZMod p), ← mul_assoc, mul_eq_right₀ ha, ← one_div, eq_div_iff ha]
  simp only [Equiv.mulRight₀_apply,e]

lemma signs (h : p ≠ 2) {t : ZMod p} (ht : t ≠ 0) : 2 ∣ r t := by
  have hn : ((t.val : ℤ) : ZMod p) ≠ 0 := by simpa
  have e : r t = legendreSym p t.val + 1 := by simpa [r] using roots h t.val
  rcases legendreSym.eq_one_or_neg_one p hn with a|a <;> rw [e,a] <;> norm_num

-- Squared coordinates encode independent sign choices. Swapping sends t to 1-t.
lemma orbits (h : p ≠ 2) (hn : (2 : ZMod p) ≠ 0) :
    ∃ k : ℤ, circle (1 : ZMod p) = 4 + (legendreSym p 2 + 1)^2 + 8*k := by
  let w (t : ZMod p) := r t * r (1-t)
  have grouped : circle (1 : ZMod p) = ∑ t, w t := by
    unfold w r circle
    simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
    conv_rhs => rw [sum_comm]
    simp [eq_sub_iff_add_eq, add_comm]
  let d := (2 : ZMod p)⁻¹
  have dd : 1-d = d := by
    rw [sub_eq_iff_eq_add, ← two_mul, mul_inv_cancel₀ hn]
  have dz : d ≠ 0 := inv_ne_zero hn
  have do' : d ≠ 1 := by intro e; rw [e,sub_self] at dd; exact zero_ne_one dd
  have axis : r (1 : ZMod p) = 2 := by simpa [r] using roots h 1
  have zero : r (0 : ZMod p) = 1 := by simp [r]
  have diag : r d = legendreSym p 2 + 1 := by
    simpa [d] using inverseRoots h 2 (by simpa)
  let b (t : ZMod p) := if t ≠ 0 ∧ t ≠ 1 ∧ t.val < (1-t).val then w t else 0
  have four : 4 ∣ ∑ t, b t := by
    apply dvd_sum
    intro t _
    unfold b
    split
    · rename_i e
      exact mul_dvd_mul (signs h e.1) (signs h (sub_ne_zero.mpr (Ne.symm e.2.1)))
    · exact dvd_zero _
  have splitW (t : ZMod p) : w t =
      (if t = 0 then 2 else 0) + (if t = 1 then 2 else 0) +
      (if t = d then (legendreSym p 2 + 1)^2 else 0) + b t + b (1-t) := by
    by_cases hz : t = 0
    · simp [hz,b,w,axis,zero,Ne.symm dz]
    by_cases ho : t = 1
    · simp [ho,b,w,axis,zero,Ne.symm do']
    by_cases hd : t = d
    · simp [hd,b,w,dd,dz,do',diag,sq]
    have ne : t.val ≠ (1-t).val := by
      intro e
      have et := ZMod.val_injective p e
      apply hd
      change t = (2 : ZMod p)⁻¹
      rw [← one_div, eq_div_iff hn, mul_two]
      linear_combination et
    have e0 : 1-t ≠ 0 := sub_ne_zero.mpr (Ne.symm ho)
    have e1 : 1-t ≠ 1 := by simpa
    rcases lt_or_gt_of_ne ne with e|e <;>
      simp [hz,ho,hd,b,e0,e1,e,not_lt.mpr e.le,w,mul_comm]
  have flip : ∑ t : ZMod p, b (1-t) = ∑ t, b t :=
    Fintype.sum_equiv (Equiv.subLeft (1 : ZMod p)) _ _ fun _ => rfl
  obtain ⟨k,hk⟩ := four
  refine ⟨k,?_⟩
  rw [grouped,sum_congr rfl (fun t _ => splitW t)]
  simp only [sum_add_distrib,flip,hk,sum_ite_eq',mem_univ,ite_true]
  ring

lemma formula (ho : p%2 = 1) (hn : (2 : ZMod p) ≠ 0)
    (hs : IsSquare (2 : ZMod p) ↔ p%8 = 1 ∨ p%8 = 7) :
    legendreSym p 2 = (-1)^((p^2-1)/8) := by
  have mod16 : p^2 % 16 = (p%8)^2 % 16 := by
    have e : p^2 = (p%8)^2 + 16 * (4*(p/8)^2 + p/8*(p%8)) := by
      conv_lhs => rw [← Nat.mod_add_div p 8]
      ring
    omega
  have hn' : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa
  have he := legendreSym.eq_one_iff p hn'
  push_cast at he
  rw [neg_one_pow_eq_pow_mod_two]
  by_cases h : p%8 = 1 ∨ p%8 = 7
  · have e : p^2 % 16 = 1 := by rcases h with h|h <;> rw [mod16,h] <;> decide
    rw [show (p^2-1)/8%2 = 0 by omega, pow_zero]
    exact he.mpr (hs.mpr h)
  · have e : p^2 % 16 = 9 := by
      rcases (show p%8 = 3 ∨ p%8 = 5 by omega) with r|r <;> rw [mod16,r] <;> decide
    rw [show (p^2-1)/8%2 = 1 by omega, pow_one]
    exact (legendreSym.eq_one_or_neg_one p hn').resolve_left (mt (he.trans hs).mp h)

/-- nt.reciprocity.two.proof-points-on-a-circle. Count axes, diagonals and free signed permutations. -/
theorem two (h : p ≠ 2) :
    (IsSquare (2 : ZMod p) ↔ p%8 = 1 ∨ p%8 = 7) ∧
    legendreSym p 2 = (-1)^((p^2-1)/8) := by
  have ho := Nat.odd_iff.mp (hp.out.odd_of_ne_two h)
  have hn : (2 : ZMod p) ≠ 0 := by
    have := hp.out.two_le
    exact_mod_cast (ZMod.natCast_eq_zero_iff 2 p).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  obtain ⟨k,hk⟩ := orbits h hn
  have count := circleCount h (1 : ZMod p)
  simp only [one_ne_zero,ite_false,legendreSym.at_neg_one h] at count
  rw [count] at hk
  have hn' : ((2 : ℤ) : ZMod p) ≠ 0 := by simpa
  have he := legendreSym.eq_one_iff p hn'
  push_cast at he
  have hs : IsSquare (2 : ZMod p) ↔ p%8 = 1 ∨ p%8 = 7 := by
    rw [← he]
    rcases (show p%4 = 1 ∨ p%4 = 3 by omega) with e|e
    · rw [ZMod.χ₄_nat_one_mod_four e] at hk
      rcases legendreSym.eq_one_or_neg_one p hn' with a|a <;> rw [a] at hk <;> norm_num at hk <;> omega
    · rw [ZMod.χ₄_nat_three_mod_four e] at hk
      rcases legendreSym.eq_one_or_neg_one p hn' with a|a <;> rw [a] at hk <;> norm_num at hk <;> omega
  exact ⟨hs,formula ho hn hs⟩
lemma primeCast (hne : p ≠ q) : (p : ZMod q) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime hp.out]
  exact not_or.mpr ⟨hq.out.ne_one, Ne.symm hne⟩

lemma compareSigns (h : q ≠ 2) {a b : ℤ} (ha : a^2 = 1) (hb : b^2 = 1)
    (e : (a : ZMod q) = b) : a = b := by
  have : Fact (2 < q) := ⟨by have := hq.out.two_le; omega⟩
  rcases sq_eq_one_iff.mp ha with rfl|rfl <;> rcases sq_eq_one_iff.mp hb with rfl|rfl <;>
    norm_num [ZMod.neg_one_ne_one, Ne.symm ZMod.neg_one_ne_one] at *

abbrev Sol (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :=
  {x : ZMod q → ZMod p // ∑ i, x i ^ 2 = 1}

lemma solCard : (Nat.card (Sol p q) : ℤ) = sphere p q := by
  let e := Fintype.equivFinOfCardEq (ZMod.card q)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold sphere
  rw [← sum_filter, ← Nat.cast_one (R := ℤ), sum_const, nsmul_eq_mul, Nat.cast_one, mul_one]
  congr 1
  apply card_bij' (fun x _ => x ∘ e.symm) (fun x _ => x ∘ e)
  · intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact (Fintype.sum_equiv e.symm _ _ fun _ => rfl).trans hx
  · intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hx
  · intro x _; funext i; simp
  · intro x _; funext i; simp

def rotate (a : Multiplicative (ZMod q)) (x : Sol p q) : Sol p q :=
  ⟨fun i => x.val (i+a.toAdd), by
    exact (Fintype.sum_equiv (Equiv.addRight a.toAdd) _ (fun j => x.val j ^ 2)
      (fun _ => rfl)).trans x.property⟩

local instance : MulAction (Multiplicative (ZMod q)) (Sol p q) where
  smul := rotate
  one_smul x := by
    apply Subtype.ext
    funext i
    change x.val (i+0) = _
    rw [add_zero]
  mul_smul a b x := by
    apply Subtype.ext
    funext i
    change x.val (i+(a.toAdd+b.toAdd)) = x.val ((i+a.toAdd)+b.toAdd)
    rw [add_assoc]

lemma rotationCount (h : p ≠ 2) (hne : q ≠ p) :
    (sphere p q : ZMod q) = 1 + (legendreSym p q : ZMod q) := by
  classical
  let G := Multiplicative (ZMod q)
  have pg : IsPGroup q G := IsPGroup.of_card (n := 1) (by
    simp [G,Nat.card_eq_fintype_card,ZMod.card])
  have cong := pg.card_modEq_card_fixedPoints (Sol p q)
  have hn := primeCast hne
  have const (x : MulAction.fixedPoints G (Sol p q)) (i : ZMod q) :
      x.val.val i = x.val.val 0 := by
    have e := congrArg (fun y : Sol p q => y.val 0)
      ((MulAction.mem_fixedPoints.mp x.property) (Multiplicative.ofAdd i))
    change x.val.val (0+i) = _ at e
    simpa using e
  have eqn (a : ZMod p) : (∑ _ : ZMod q, a^2) = 1 ↔ a^2 = (q : ZMod p)⁻¹ := by
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul,← one_div,eq_div_iff hn,mul_comm]
  let E : MulAction.fixedPoints G (Sol p q) ≃ {a : ZMod p // a^2 = (q : ZMod p)⁻¹} :=
    { toFun := fun x => ⟨x.val.val 0, (eqn _).mp (by
        have hx := x.val.property
        rw [sum_congr rfl (fun i _ => congrArg (fun t => t^2) (const x i))] at hx
        exact hx)⟩
      invFun := fun a => ⟨⟨fun _ => a.val, (eqn _).mpr a.property⟩,
        MulAction.mem_fixedPoints.mpr fun _ => rfl⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (funext fun i => (const x i).symm))
      right_inv := fun _ => rfl }
  have fc : (Nat.card (MulAction.fixedPoints G (Sol p q)) : ℤ) = legendreSym p q + 1 := by
    rw [Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_subtype]
    have e := inverseRoots h q (by simpa)
    rw [Int.cast_natCast] at e
    unfold r at e
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at e
    exact e
  rw [← solCard,add_comm,← Int.cast_one,← Int.cast_add,← fc,Int.cast_natCast,Int.cast_natCast]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr cong

/-- nt.reciprocity.reciprocity.proof-points-on-a-sphere. Compare cyclic fixed points with the odd-dimensional count. -/
theorem reciprocity (h : p ≠ 2) (k : q ≠ 2) (hne : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1)^(((p-1)/2)*((q-1)/2)) := by
  have first := rotationCount h hne.symm
  have op := Nat.odd_iff.mp (hp.out.odd_of_ne_two h)
  have oq := Nat.odd_iff.mp (hq.out.odd_of_ne_two k)
  have pn := primeCast hne
  have qn := primeCast hne.symm
  have ps := legendreSym.sq_one q (a := p) (by simpa)
  have qs := legendreSym.sq_one p (a := q) (by simpa)
  let s : ℤ := (-1)^(((p-1)/2)*((q-1)/2))
  have second : (sphere p q : ZMod q) = 1 + ((s * legendreSym q p : ℤ) : ZMod q) := by
    have minus : legendreSym p (-1) = (-1)^((p-1)/2) := by
      rw [legendreSym.at_neg_one h,ZMod.χ₄_eq_neg_one_pow op,show (p-1)/2 = p/2 by omega]
    have e : (p : ZMod q)^((q-1)/2) = (legendreSym q p : ZMod q) := by
      rw [legendreSym.eq_pow,Int.cast_natCast,show (q-1)/2 = q/2 by omega]
    rw [sphereCount h q (hq.out.odd_of_ne_two k),minus]
    unfold s
    push_cast
    rw [mul_pow,← pow_mul, e]
    conv_lhs =>
      lhs
      rw [show q-1 = (q-1)/2*2 by omega,pow_mul,e,← Int.cast_pow,ps,Int.cast_one]
  have ss : s^2 = 1 := by unfold s; rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have agree := compareSigns k qs (show (s * legendreSym q p)^2 = 1 by rw [mul_pow,ss,ps,one_mul])
    (add_left_cancel (first.symm.trans second))
  rw [agree,mul_left_comm,← sq,ps,mul_one]

-- Spell out what the product says about the two square tests.
/-- nt.reciprocity.reciprocity.proof-points-on-a-sphere. The two residue-class cases of the law. -/
theorem squareCases (h : p ≠ 2) (k : q ≠ 2) (hne : p ≠ q) :
    ((p%4 = 1 ∨ q%4 = 1) → (IsSquare (p : ZMod q) ↔ IsSquare (q : ZMod p))) ∧
    ((p%4 = 3 ∧ q%4 = 3) → (IsSquare (p : ZMod q) ↔ ¬ IsSquare (q : ZMod p))) := by
  have pn := primeCast hne
  have qn := primeCast hne.symm
  have a : ((p : ℤ) : ZMod q) ≠ 0 := by simpa
  have b : ((q : ℤ) : ZMod p) ≠ 0 := by simpa
  have ea := legendreSym.eq_one_iff q a
  have eb := legendreSym.eq_one_iff p b
  rw [Int.cast_natCast] at ea eb
  rw [← ea,← eb]
  have prod := reciprocity h k hne
  rw [pow_mul,neg_one_pow_eq_pow_mod_two ((p-1)/2)] at prod
  constructor
  · intro e
    have pos : legendreSym q p * legendreSym p q = 1 := by
      rcases e with e|e
      · simpa only [show (p-1)/2%2 = 0 by omega,pow_zero,one_pow] using prod
      · rw [prod,← pow_mul,Nat.mul_comm,pow_mul,neg_one_pow_eq_pow_mod_two ((q-1)/2),
          show (q-1)/2%2 = 0 by omega,pow_zero,one_pow]
    constructor <;> intro he <;> simpa [he] using pos
  · rintro ⟨ep,eq⟩
    rw [show (p-1)/2%2 = 1 by omega,pow_one,neg_one_pow_eq_pow_mod_two,
      show (q-1)/2%2 = 1 by omega,pow_one] at prod
    rcases legendreSym.eq_one_or_neg_one q a with e|e <;>
      rcases legendreSym.eq_one_or_neg_one p b with f|f <;> norm_num [e,f] at prod <;> norm_num [e,f]
end Arche.Lessons.Reciprocity.SphereProofs
