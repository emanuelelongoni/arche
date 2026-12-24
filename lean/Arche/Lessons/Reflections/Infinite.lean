import Mathlib
noncomputable section
namespace Arche.Lessons.Reflections.Infinite
open Subgroup
-- Directions in turns. The second mirror makes angle πa with the first.
abbrev T := AddCircle (1 : ℝ)
def flip (a : T) : Equiv.Perm T := ⟨fun x => a-x, fun x => a-x,
  fun x => sub_sub_cancel a x, fun x => sub_sub_cancel a x⟩
def turn (a : T) := flip a * flip 0
def mirrors (a : T) := closure ({flip a,flip 0} : Set (Equiv.Perm T))
lemma act (a x : T) : turn a x = a+x := by
  change a-(0-x) = _
  abel
lemma power (a x : T) (k : ℕ) : (turn a ^ k) x = k • a + x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,act,add_smul,one_smul]; abel
lemma ord (a : T) : orderOf (turn a) = addOrderOf a := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    ext x
    simp [power]
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    simpa using (power a 0 (orderOf (turn a))).symm

lemma outside (a : T) : flip 0 ∉ zpowers (turn a) := by
  rintro ⟨k,h⟩
  have tr : ∀ x, (turn a ^ k) x = (turn a ^ k) 0 + x := by
    cases k with
    | ofNat n => simp [power]
    | negSucc n =>
      rw [zpow_negSucc]
      intro x
      apply (turn a ^ (n+1)).injective
      have cancel (x : T) : (turn a ^ (n+1)) ((turn a ^ (n+1))⁻¹ x) = x := by simp
      rw [cancel, power]
      have e := cancel 0
      rw [power] at e
      rw [← add_assoc,e,zero_add]
  change turn a ^ k = _ at h
  rw [h] at tr
  let x : T := ((1/3 : ℝ) : T)
  have ex : 0-x = (0-0 : T)+x := tr x
  have d : 2 • x = 0 := by rw [two_smul]; grind
  have o : addOrderOf x = 3 := by
    simpa [x] using AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (show 0 < 3 by decide)
  have := addOrderOf_dvd_of_nsmul_eq_zero d
  rw [o] at this
  norm_num at this

lemma forms (a : T) (g : Equiv.Perm T) (hg : g ∈ mirrors a) :
    g ∈ zpowers (turn a) ∨ g * flip 0 ∈ zpowers (turn a) := by
  let H := zpowers (turn a)
  have sq (x : T) : flip x * flip x = 1 := by ext y; exact sub_sub_cancel x y
  have step (x : Equiv.Perm T) (y : Equiv.Perm T) (hy : y ∈ ({flip a,flip 0} : Set _))
      (h : x ∈ H ∨ x * flip 0 ∈ H) : x*y ∈ H ∨ x*y*flip 0 ∈ H := by
    have r : flip a * flip 0 ∈ H := mem_zpowers _
    rcases hy with rfl|hy
    · rcases h with h|h
      · exact Or.inr (by rw [mul_assoc]; exact H.mul_mem h r)
      · left
        have := H.mul_mem h (H.inv_mem r)
        rwa [mul_inv_rev, inv_eq_of_mul_eq_one_right (sq 0),
          inv_eq_of_mul_eq_one_right (sq a), ← mul_assoc, mul_assoc x, sq, mul_one] at this
    · rw [Set.mem_singleton_iff] at hy
      rw [hy,mul_assoc x,sq,mul_one]
      exact h.symm
  unfold mirrors at hg
  induction hg using closure_induction_right with
  | one => exact Or.inl (H.one_mem)
  | mul_right x _ y hy ih => exact step x y hy ih
  | mul_inv_cancel x _ y hy ih =>
    have e : y*y = 1 := by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy; rcases hy with rfl|rfl <;> apply sq
    rw [inv_eq_of_mul_eq_one_right e]
    exact step x y hy ih

lemma size (a : T) : Nat.card (mirrors a) = 2 * addOrderOf a := by
  let H := zpowers (turn a)
  have m : flip 0 ∈ mirrors a := subset_closure (by simp)
  have inc : H ≤ mirrors a := zpowers_le.mpr ((mirrors a).mul_mem (subset_closure (by simp)) m)
  let f : Bool × H → mirrors a := fun ⟨b,x⟩ =>
    if b then ⟨x.val * flip 0,(mirrors a).mul_mem (inc x.property) m⟩ else ⟨x.val,inc x.property⟩
  have dis (x y : H) (e : x.val = y.val * flip 0) : False := by
    have := H.mul_mem (H.inv_mem y.property) x.property
    rw [e,inv_mul_cancel_left] at this
    exact outside a this
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨b,x⟩ ⟨c,y⟩ e
      have h := congrArg Subtype.val e
      cases b <;> cases c <;> simp [f] at h ⊢
      · exact h
      · exact dis x y h
      · exact dis y x h.symm
      · exact h
    · rintro ⟨g,hg⟩
      rcases forms a g hg with h|h
      · exact ⟨(false,⟨g,h⟩),rfl⟩
      · refine ⟨(true,⟨_,h⟩),Subtype.ext ?_⟩
        change g * flip 0 * flip 0 = g
        rw [mul_assoc, show flip 0 * flip 0 = 1 by ext x; exact sub_sub_cancel (0 : T) x,mul_one]
  rw [← Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod,Nat.card_zpowers,ord]
  simp

/-- grp.reflections.false-finite.witness, including the rational-angle criterion. -/
theorem witness :
    orderOf (turn (Real.sqrt 2 : ℝ)) = 0 ∧ Infinite (mirrors (Real.sqrt 2 : ℝ)) ∧
    (∀ a : ℝ, Finite (mirrors a) ↔ ∃ q : ℚ, (q : ℝ) = a) ∧
    ∀ (i : ℤ) (m : ℕ), 0 < m → i.natAbs.gcd m = 1 →
      orderOf (turn ((i : ℝ)/(m : ℝ))) = m ∧ Nat.card (mirrors ((i : ℝ)/(m : ℝ))) = 2*m := by
  have crit (a : ℝ) : Finite (mirrors a) ↔ ∃ q : ℚ, (q : ℝ) = a := by
    have t := Nat.card_pos_iff (α := ↥(mirrors a))
    rw [size] at t
    rw [← show 0 < 2 * addOrderOf (a : T) ↔ Finite (mirrors a) by simpa only [and_iff_right (inferInstance : Nonempty ↥(mirrors a))] using t]
    simp [addOrderOf_pos_iff,AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div]
  have no : ¬ Finite (mirrors (Real.sqrt 2 : ℝ)) := (crit _).not.mpr irrational_sqrt_two
  have inf : Infinite (mirrors (Real.sqrt 2 : ℝ)) := ⟨no⟩
  have h := Nat.card_eq_zero_of_infinite (α := ↥(mirrors (Real.sqrt 2 : ℝ)))
  rw [size] at h
  refine ⟨by rw [ord]; omega,inf,crit,?_⟩
  intro i m hm hi
  rw [ord,size]
  have e := AddCircle.addOrderOf_div_of_gcd_eq_one' (p := (1 : ℝ)) hm hi
  simp only [mul_one] at e
  rw [e]
  trivial
lemma translate (a : T) (k : ℤ) (x : T) : (turn a ^ k) x = k • a + x := by
  cases k with
  | ofNat n => simp [power]
  | negSucc n =>
    rw [zpow_negSucc]
    apply (turn a ^ (n+1)).injective
    have cancel (y : T) : (turn a ^ (n+1)) ((turn a ^ (n+1))⁻¹ y) = y := by simp
    rw [cancel,power]
    simp [Int.negSucc_eq,add_smul]
    abel

/-- grp.reflections.false-finite.witness, last sentence for adjacent mirrors.
Angles are measured in units of π. -/
theorem adjacent (a m : ℕ) (ha : 0 < a) (hm : 0 < m) (cop : a.gcd m = 1)
    (gap : ∀ t : ℝ, 0 < t → t < (a : ℝ)/m →
      flip t ∉ mirrors ((a : ℝ)/(m : ℝ))) :
    (a : ℝ)/m = 1/(m : ℝ) := by
  let r : ℝ := (a : ℝ)/m
  let k := Nat.gcdA a m
  have bez : (1 : ℝ) = a*(k : ℝ)+m*(Nat.gcdB a m : ℝ) := by
    have e := Nat.gcd_eq_gcd_ab a m
    rw [cop] at e
    exact_mod_cast e
  have first : ((1/(m : ℝ) : ℝ) : T) = k • (r : T) := by
    rw [← AddCircle.coe_zsmul,← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
    refine ⟨Nat.gcdB a m,?_⟩
    rw [zsmul_eq_mul,zsmul_eq_mul]
    unfold r
    field_simp
    linarith
  have mem : flip ((1/(m : ℝ) : ℝ) : T) ∈ mirrors r := by
    have f : flip 0 ∈ mirrors r := subset_closure (by simp)
    have g : turn r ∈ mirrors r := (mirrors r).mul_mem (subset_closure (by simp)) f
    have e : flip ((1/(m : ℝ) : ℝ) : T) = turn r ^ k * flip 0 := by
      ext x
      rw [Equiv.Perm.mul_apply,translate,first]
      change k • (r : T) - x = k • (r : T) + (0-x)
      abel
    rw [e]
    exact (mirrors r).mul_mem ((mirrors r).zpow_mem g k) f
  have le : (a : ℝ)/m ≤ 1/(m : ℝ) := le_of_not_gt fun h => gap _ (by positivity) h mem
  exact le_antisymm le (div_le_div_of_nonneg_right (by exact_mod_cast ha) (by positivity))
open Real
-- The normals in the two-dimensional section are (0,1) and
-- (sin θ,-cos θ). Every root has coefficients of one sign in the simple basis.
def coherent (r : ℝ) := ∀ t : ℝ, flip t ∈ mirrors r → ∃ x y : ℝ,
  sin (π*t) = y*sin (π*r) ∧ -cos (π*t) = x-y*cos (π*r) ∧
  ((0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0))

/-- grp.reflections.false-finite.witness. Simple-root sign coherence
rules out intermediate mirrors in the rank-two section. -/
theorem simpleAngle (a m : ℕ) (ha : 0 < a) (lt : a < m) (cop : a.gcd m = 1)
    (signs : coherent ((a : ℝ)/m)) : π*((a : ℝ)/m) = π/m := by
  have hm : 0 < m := by omega
  suffices (a : ℝ)/m = 1/(m : ℝ) by rw [this]; ring
  apply adjacent a m ha hm cop
  intro t ht tr mem
  let r := (a : ℝ)/m
  have small : r < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast lt)
  have lo : 0 < π*t := by positivity
  have mid : π*t < π*r := mul_lt_mul_of_pos_left tr pi_pos
  have hi : π*r < π := mul_lt_of_lt_one_right pi_pos small
  have st := sin_pos_of_pos_of_lt_pi lo (mid.trans hi)
  have sr := sin_pos_of_pos_of_lt_pi (lo.trans mid) hi
  have sd := sin_pos_of_pos_of_lt_pi (sub_pos.mpr mid) (by linarith)
  rw [sin_sub] at sd
  obtain ⟨x,y,hx,hy,h⟩ := signs t mem
  change sin (π*t) = y*sin (π*r) at hx
  change -cos (π*t) = x-y*cos (π*r) at hy
  rcases h with h|h
  · have eq : sin (π*r)*cos (π*t) - cos (π*r)*sin (π*t) = -x*sin (π*r) := by
      linear_combination -sin (π*r)*hy - cos (π*r)*hx
    nlinarith [mul_nonneg h.1 sr.le]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h.2 sr.le]
end Arche.Lessons.Reflections.Infinite
