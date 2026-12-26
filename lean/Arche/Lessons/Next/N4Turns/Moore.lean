import Mathlib
import Arche.Lessons.Loops.GroupLaws

/-!
Loops with a duration. Their product is associative with a neutral element, without homotopies, and
only the neutral walk has an inverse.
-/

open scoped unitInterval
noncomputable section
namespace Arche.Lessons.Next.N4Turns.Moore
open Arche.Lessons.Loops

variable {X : Type*} [TopologicalSpace X] {b : X}

/-- A walk at `b`: a duration `r ≥ 0` and a continuous map `[0,r] → X` from `b` to `b`. -/
structure Walk (b : X) where
  r : ℝ
  nonneg : 0 ≤ r
  path : C(Set.Icc 0 r,X)
  start : path ⟨0,le_rfl,nonneg⟩ = b
  finish : path ⟨r,nonneg,le_rfl⟩ = b

namespace Walk

/-- The position at every real time: the walk rests before the beginning and after the end. This is
only a tool, for continuity and for comparisons. -/
def at' (w : Walk b) (s : ℝ) : X := w.path (Set.projIcc 0 w.r w.nonneg s)

lemma at_cont (w : Walk b) : Continuous w.at' := w.path.continuous.comp continuous_projIcc
lemma at_mem (w : Walk b) (s : Set.Icc 0 w.r) : w.at' s = w.path s := by
  unfold at'; rw [Set.projIcc_val]
lemma at_zero (w : Walk b) : w.at' 0 = b := (w.at_mem ⟨0,le_rfl,w.nonneg⟩).trans w.start
lemma at_end (w : Walk b) : w.at' w.r = b := (w.at_mem ⟨w.r,w.nonneg,le_rfl⟩).trans w.finish

/-- Two walks are equal if their durations are equal and their positions at all times in between. -/
lemma ext' {u v : Walk b} (hr : u.r = v.r) (h : ∀ s, 0 ≤ s → s ≤ u.r → u.at' s = v.at' s) :
    u = v := by
  obtain ⟨r,hr0,p,p0,p1⟩ := u
  obtain ⟨r',hr0',q,q0,q1⟩ := v
  obtain rfl : r = r' := hr
  obtain rfl : p = q := by
    ext s
    have := h s s.property.1 s.property.2
    rwa [at_mem ⟨r,hr0,p,p0,p1⟩ s,at_mem ⟨r,hr0',q,q0,q1⟩ s] at this
  rfl

/-- The product: first `u`, then `v`. -/
instance : Mul (Walk b) where
  mul u v :=
    { r := u.r + v.r
      nonneg := add_nonneg u.nonneg v.nonneg
      path := ⟨fun s => if s.val ≤ u.r then u.at' s else v.at' (s - u.r),
        continuous_if_le continuous_subtypeVal continuous_const
          (u.at_cont.comp continuous_subtypeVal).continuousOn
          (v.at_cont.comp (by fun_prop)).continuousOn
          (fun s hs => by rw [hs,at_end,sub_self,at_zero])⟩
      start := by simp [u.nonneg,at_zero]
      finish := by
        change (if u.r + v.r ≤ u.r then u.at' (u.r + v.r) else v.at' (u.r + v.r - u.r)) = b
        split_ifs with h
        · rw [show u.r + v.r = u.r by linarith [v.nonneg],at_end]
        · rw [add_sub_cancel_left,at_end] }

lemma mul_r (u v : Walk b) : (u * v).r = u.r + v.r := rfl
lemma mul_at (u v : Walk b) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ u.r + v.r) :
    (u * v).at' s = if s ≤ u.r then u.at' s else v.at' (s - u.r) :=
  (u * v).at_mem ⟨s,h0,h1⟩

/-- The product is the one of the problem. -/
lemma mul_first (u v : Walk b) (s : ℝ) (h0 : 0 ≤ s) (h : s ≤ u.r) :
    (u * v).path ⟨s,h0,h.trans (le_add_of_nonneg_right v.nonneg)⟩ = u.path ⟨s,h0,h⟩ := by
  rw [← at_mem,← at_mem,mul_at _ _ _ h0 (h.trans (le_add_of_nonneg_right v.nonneg)),ite_eq_left h]
lemma mul_second (u v : Walk b) (s : ℝ) (h : u.r ≤ s) (h1 : s ≤ u.r + v.r) :
    (u * v).path ⟨s,u.nonneg.trans h,h1⟩ =
      v.path ⟨s - u.r,sub_nonneg.mpr h,sub_le_iff_le_add'.mpr h1⟩ := by
  rw [← at_mem,← at_mem,mul_at _ _ _ (u.nonneg.trans h) h1]
  split_ifs with q
  · obtain rfl : s = u.r := le_antisymm q h
    simp only [sub_self,at_end,at_zero]
  · rfl

/-- The walk of duration `0`. -/
def still (b : X) : Walk b := ⟨0,le_rfl,ContinuousMap.const _ b,rfl,rfl⟩

/-- Step 1: both products run through `u`, then `v`, then `w`. -/
lemma assoc (u v w : Walk b) : (u * v) * w = u * (v * w) := by
  refine ext' (by simp only [mul_r,add_assoc]) fun s h0 h1 => ?_
  simp only [mul_r] at h1
  have := u.nonneg
  have := v.nonneg
  have := w.nonneg
  rw [mul_at _ _ s h0 (by simpa only [mul_r] using h1),
    mul_at u (v * w) s h0 (by simp only [mul_r]; linarith)]
  simp only [mul_r]
  by_cases a : s ≤ u.r
  · rw [ite_eq_left (by linarith),ite_eq_left a,mul_at _ _ s h0 (by linarith),ite_eq_left a]
  rw [ite_eq_right a,mul_at v w (s - u.r) (by linarith) (by linarith)]
  by_cases c : s ≤ u.r + v.r
  · rw [ite_eq_left c,ite_eq_left (by linarith),mul_at _ _ s h0 c,ite_eq_right a]
  · rw [ite_eq_right c,ite_eq_right (by linarith),sub_sub]

/-- Step 1: a product with the walk of duration `0` changes nothing. -/
lemma still_mul (w : Walk b) : still b * w = w := by
  refine ext' (zero_add _) fun s h0 h1 => ?_
  rw [mul_at _ _ s h0 h1]
  split_ifs with h
  · obtain rfl : s = 0 := le_antisymm h h0
    rw [at_zero,at_zero]
  · rw [show s - (still b).r = s from sub_zero s]
lemma mul_still (w : Walk b) : w * still b = w := by
  refine ext' (add_zero _) fun s h0 h1 => ?_
  rw [mul_at _ _ s h0 h1,ite_eq_left (h1.trans (add_zero w.r).le)]

/-- There is only one walk with the duration `0`. -/
lemma only_still (w : Walk b) (h : w.r = 0) : w = still b := by
  refine ext' h fun s h0 h1 => ?_
  obtain rfl : s = 0 := le_antisymm (h1.trans h.le) h0
  rw [at_zero,at_zero]

/-- Step 2. -/
lemma inverse (w : Walk b) : (∃ v, w * v = still b) ↔ w = still b := by
  constructor
  · rintro ⟨v,h⟩
    have sum : w.r + v.r = 0 := congrArg Walk.r h
    exact only_still w (by linarith [w.nonneg,v.nonneg])
  · rintro rfl
    exact ⟨still b,still_mul _⟩

/-- The loop `s ↦ α(rs)` on `[0,1]`. -/
def loop (w : Walk b) : Path b b where
  toFun s := w.path ⟨w.r * s,mul_nonneg w.nonneg s.property.1,
    mul_le_of_le_one_right w.nonneg s.property.2⟩
  continuous_toFun := by fun_prop
  source' := by simpa using w.start
  target' := by simpa using w.finish

lemma loop_at (w : Walk b) (s : I) : w.loop s = w.at' (w.r * s) := (w.at_mem _).symm

/-- The class of the loop that belongs to `w`. -/
def Φ (w : Walk b) : Path.Homotopic.Quotient b b := Path.Homotopic.Quotient.mk w.loop

/-- Step 3 for `r + q > 0`: with the timetable `φ` the loop of the product is the product of the
loops. -/
lemma change_speed (w v : Walk b) (pos : 0 < w.r + v.r) :
    (w.loop.trans v.loop).Homotopic (w * v).loop := by
  have hw := w.nonneg
  have hv := v.nonneg
  let p := w.r / (w.r + v.r)
  have p0 : 0 ≤ p := div_nonneg hw pos.le
  have p1 : p ≤ 1 := (div_le_one pos).mpr (by linarith)
  have pr : (w.r + v.r) * p = w.r := mul_div_cancel₀ _ pos.ne'
  -- linear with `φ 0 = 0`, `φ (1/2) = p`, `φ 1 = 1`
  let u (s : I) : ℝ := if s.val ≤ 1/2 then 2 * s.val * p else p + (2 * s.val - 1) * (1 - p)
  have cu : Continuous u := continuous_if_le (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (fun s hs => by rw [hs]; ring)
  have bu (s : I) : u s ∈ I := by
    have s0 := s.property.1
    have s1 := s.property.2
    unfold u
    split_ifs with h
    · constructor <;> nlinarith
    · push Not at h
      constructor <;> nlinarith
  let φ (s : I) : I := ⟨u s,bu s⟩
  have h := GroupLaws.timetable (w * v).loop φ (cu.subtype_mk bu)
    (by ext; norm_num [φ,u]) (by ext; norm_num [φ,u])
  -- `σ ∘ φ` is the product of the two loops
  have eq : (w * v).loop.reparam φ (cu.subtype_mk bu) (by ext; norm_num [φ,u])
      (by ext; norm_num [φ,u]) = w.loop.trans v.loop := by
    ext s
    have s0 := s.property.1
    have s1 := s.property.2
    rw [Path.coe_reparam,Function.comp_apply,loop_at,Path.trans_apply]
    have m := bu s
    rw [mul_r,mul_at _ _ _ (mul_nonneg pos.le m.1) (mul_le_of_le_one_right pos.le m.2)]
    change (if (w.r + v.r) * u s ≤ w.r then w.at' ((w.r + v.r) * u s)
      else v.at' ((w.r + v.r) * u s - w.r)) = _
    by_cases c : s.val ≤ 1/2
    · have val : (w.r + v.r) * u s = w.r * (2 * s.val) := by
        unfold u; rw [ite_eq_left c]; linear_combination (2 * s.val) * pr
      rw [dite_eq_left c,val,ite_eq_left (mul_le_of_le_one_right hw (by linarith)),loop_at]
    · have val : (w.r + v.r) * u s = w.r + v.r * (2 * s.val - 1) := by
        unfold u; rw [ite_eq_right c]; linear_combination (2 - 2 * s.val) * pr
      rw [dite_eq_right c,val,loop_at]
      push Not at c
      have nn : 0 ≤ v.r * (2 * s.val - 1) := mul_nonneg hv (by linarith)
      split_ifs with d
      · -- here the second walk is still at its beginning
        have z : v.r * (2 * s.val - 1) = 0 := by linarith
        change w.at' (w.r + v.r * (2 * s.val - 1)) = v.at' (v.r * (2 * s.val - 1))
        rw [z,add_zero,at_end,at_zero]
      · rw [add_sub_cancel_left]
  rw [eq] at h
  exact h

/-- Step 3. -/
lemma Φ_mul (w v : Walk b) :
    letI := GroupLaws.loopGroup b
    Φ (w * v) = Φ w * Φ v := by
  let := GroupLaws.loopGroup b
  rcases (add_nonneg w.nonneg v.nonneg).eq_or_lt with h | h
  · -- for the duration `0` all classes are neutral
    have hw := only_still w (by linarith [w.nonneg,v.nonneg])
    have hv := only_still v (by linarith [w.nonneg,v.nonneg])
    rw [hw,hv,still_mul]
    exact (mul_one (1 : Path.Homotopic.Quotient b b)).symm
  · exact (Path.Homotopic.Quotient.eq.mpr (change_speed w v h)).symm

/-- Step 3: a loop on `[0,1]` is a walk of duration `1`. -/
lemma Φ_onto (x : Path.Homotopic.Quotient b b) : ∃ w : Walk b, Φ w = x := by
  obtain ⟨α,rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  let w : Walk b := ⟨1,zero_le_one,α.toContinuousMap,α.source,α.target⟩
  refine ⟨w,congrArg Path.Homotopic.Quotient.mk ?_⟩
  ext s
  exact congrArg α (Subtype.ext (one_mul s.val))

end Walk
open Walk

/-- `x.top.turns.moore.solution`. The first part says that the product is the one of the problem. -/
theorem moore (b : X) :
    (∀ u v : Walk b, (u * v).r = u.r + v.r ∧
      (∀ s (h0 : 0 ≤ s) (h : s ≤ u.r) (h1 : s ≤ (u * v).r),
        (u * v).path ⟨s,h0,h1⟩ = u.path ⟨s,h0,h⟩) ∧
      ∀ s (h : 0 ≤ s) (h0 : 0 ≤ s - u.r) (h1 : s ≤ (u * v).r) (h2 : s - u.r ≤ v.r),
        (u * v).path ⟨s,h,h1⟩ = v.path ⟨s - u.r,h0,h2⟩) ∧
    (∀ u v w : Walk b, (u * v) * w = u * (v * w)) ∧
    (∃ ε : Walk b, ε.r = 0 ∧ (∀ w : Walk b, ε * w = w ∧ w * ε = w) ∧
      ∀ w : Walk b, (∃ v, w * v = ε) ↔ w = ε) ∧
    (letI := GroupLaws.loopGroup b
     ∀ w v : Walk b, Φ (w * v) = Φ w * Φ v) ∧
    ∀ x : Path.Homotopic.Quotient b b, ∃ w : Walk b, Φ w = x :=
  ⟨fun u v => ⟨rfl,fun s h0 h _ => mul_first u v s h0 h,
      fun s _ h0 h1 _ => mul_second u v s (sub_nonneg.mp h0) h1⟩,
    assoc,⟨still b,rfl,fun w => ⟨still_mul w,mul_still w⟩,inverse⟩,Φ_mul,Φ_onto⟩

end Arche.Lessons.Next.N4Turns.Moore
