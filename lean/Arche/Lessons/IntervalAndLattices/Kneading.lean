import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

open Set Function
noncomputable section
namespace Arche.Lessons.IntervalAndLattices.Kneading

/-- The letters `L < C < R`. -/
abbrev Letter := Fin 3
abbrev L : Letter := 0
abbrev C : Letter := 1
abbrev R : Letter := 2

/-- Finite or infinite sequences of letters: `none` after the end. -/
abbrev Word := ℕ → Option Letter

/-- The maps of the statement, as real functions that preserve `[0,1]`. -/
structure Unimodal (f : ℝ → ℝ) : Prop where
  maps : MapsTo f (Icc 0 1) (Icc 0 1)
  cont : ContinuousOn f (Icc 0 1)
  zero : f 0 = 0
  one : f 1 = 0
  up : StrictMonoOn f (Icc 0 (1/2))
  down : StrictAntiOn f (Icc (1/2) 1)

def letter (x : ℝ) : Letter := if x < 1/2 then L else if x = 1/2 then C else R

open Classical in
/-- The itinerary, which stops after the first `C`. -/
def itin (f : ℝ → ℝ) (x : ℝ) : Word := fun n =>
  if ∀ i < n, f^[i] x ≠ 1/2 then some (letter (f^[n] x)) else none

def kneading (f : ℝ → ℝ) : Word := itin f (f (1/2))

/-- The number of letters `R` among the first `n`. -/
def cnt (s : Word) (n : ℕ) : ℕ := ((Finset.range n).filter fun i => s i = some R).card

/-- `s ≺ t`: a common word of length `n`, then different letters `a`, `b`, whose
order is reversed if the word has an odd number of letters `R`. -/
def Prec (s t : Word) : Prop := ∃ n a b, (∀ i < n, s i = t i) ∧ s n = some a ∧ t n = some b ∧
  ((Even (cnt s n) ∧ a < b) ∨ (¬Even (cnt s n) ∧ b < a))

lemma letter_L {x : ℝ} : letter x = L ↔ x < 1/2 := by
  unfold letter
  split_ifs with h h'
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h
  · exact iff_of_false (by decide) h
lemma letter_C {x : ℝ} : letter x = C ↔ x = 1/2 := by
  unfold letter
  split_ifs with h h'
  · exact iff_of_false (by decide) h.ne
  · exact iff_of_true rfl h'
  · exact iff_of_false (by decide) h'
lemma letter_R {x : ℝ} : letter x = R ↔ 1/2 < x := by
  unfold letter
  split_ifs with h h'
  · exact iff_of_false (by decide) h.not_gt
  · exact iff_of_false (by decide) h'.not_gt
  · exact iff_of_true rfl (lt_of_le_of_ne (not_lt.mp h) (Ne.symm h'))
lemma letter_mono {x y : ℝ} (h : x ≤ y) : letter x ≤ letter y := by
  unfold letter; split_ifs <;> first | decide | (exfalso; grind)

lemma cnt_succ (s : Word) (n : ℕ) :
    cnt s (n+1) = cnt s n + if s n = some R then 1 else 0 := by
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp

lemma itin_some {f : ℝ → ℝ} {x : ℝ} {n : ℕ} {a : Letter} (h : itin f x n = some a) :
    (∀ i < n, f^[i] x ≠ 1/2) ∧ letter (f^[n] x) = a := by
  unfold itin at h
  split_ifs at h with h'
  exact ⟨h', Option.some.inj h⟩

lemma itin_of {f : ℝ → ℝ} {x : ℝ} {n : ℕ} (h : ∀ i < n, f^[i] x ≠ 1/2) :
    itin f x n = some (letter (f^[n] x)) := by
  unfold itin; rw [ite_eq_left h]

lemma itin_none {f : ℝ → ℝ} {x : ℝ} {n : ℕ} :
    itin f x n = none ↔ ∃ i < n, itin f x i = some C := by
  constructor
  · intro h
    have h' : ∃ i, i < n ∧ f^[i] x = 1/2 := by
      by_contra hh; push Not at hh
      rw [itin_of hh] at h; cases h
    classical
    refine ⟨Nat.find h', (Nat.find_spec h').1, ?_⟩
    rw [itin_of fun i hi e => Nat.find_min h' hi ⟨hi.trans (Nat.find_spec h').1, e⟩,
      letter_C.mpr (Nat.find_spec h').2]
  · rintro ⟨i,hi,h⟩
    have e := letter_C.mp (itin_some h).2
    unfold itin
    rw [ite_eq_right]
    exact fun h => h i hi e

section
variable {f : ℝ → ℝ} (hf : Unimodal f)
include hf

lemma iter_mem {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) : f^[n] x ∈ Icc (0:ℝ) 1 :=
  hf.maps.iterate n hx

/-- Step 1. The order along a common word without `C`. -/
lemma order {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x < y) (n : ℕ)
    (hn : ∀ i < n, f^[i] x ≠ 1/2) (hc : ∀ i < n, letter (f^[i] x) = letter (f^[i] y)) :
    (Even (cnt (itin f x) n) → f^[n] x < f^[n] y) ∧
    (¬Even (cnt (itin f x) n) → f^[n] y < f^[n] x) := by
  induction n with
  | zero => simp [cnt, hxy]
  | succ n ih =>
    have ih := ih (fun i hi => hn i (by omega)) (fun i hi => hc i (by omega))
    have mx := iter_mem hf hx n
    have my := iter_mem hf hy n
    have e := hc n (by omega)
    have letterEq := itin_of (f := f) (x := x) (n := n) (fun i hi => hn i (by omega))
    rw [cnt_succ, letterEq, iterate_succ_apply', iterate_succ_apply']
    rcases lt_or_gt_of_ne (hn n (by omega)) with h | h
    · -- both points on the left
      have hl := letter_L.mpr h
      have h' := letter_L.mp (e ▸ hl)
      rw [hl, ite_eq_right (by decide), add_zero]
      exact ⟨fun p => hf.up ⟨mx.1,h.le⟩ ⟨my.1,h'.le⟩ (ih.1 p),
        fun p => hf.up ⟨my.1,h'.le⟩ ⟨mx.1,h.le⟩ (ih.2 p)⟩
    · -- both points on the right
      have hr := letter_R.mpr h
      have h' := letter_R.mp (e ▸ hr)
      rw [hr, ite_eq_left rfl, Nat.even_add_one, not_not]
      exact ⟨fun p => hf.down ⟨h'.le,my.2⟩ ⟨h.le,mx.2⟩ (ih.2 p),
        fun p => hf.down ⟨h.le,mx.2⟩ ⟨h'.le,my.2⟩ (ih.1 p)⟩

/-- Step 2, the first sentence of (a). -/
lemma partA {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (h : Prec (itin f x) (itin f y)) : x < y := by
  obtain ⟨n,a,b,common,ha,hb,hab⟩ := h
  obtain ⟨nx,ha'⟩ := itin_some ha
  obtain ⟨ny,hb'⟩ := itin_some hb
  have letters : ∀ i < n, letter (f^[i] y) = letter (f^[i] x) := fun i hi => by
    have e := common i hi
    rw [itin_of fun j hj => nx j (hj.trans hi), itin_of fun j hj => ny j (hj.trans hi)] at e
    exact (Option.some.inj e).symm
  have same : cnt (itin f y) n = cnt (itin f x) n := by
    unfold cnt
    congr 1
    exact Finset.filter_congr fun i hi => by rw [common i (Finset.mem_range.mp hi)]
  rcases lt_trichotomy x y with l | e | l
  · exact l
  · subst e
    rw [ha'] at hb'
    subst hb'
    exact absurd hab (by simp)
  · exfalso
    have o := order hf hy hx l n ny letters
    rw [same] at o
    rcases hab with ⟨p,q⟩ | ⟨p,q⟩
    · have := letter_mono (o.1 p).le
      rw [ha',hb'] at this
      exact absurd q (not_lt.mpr this)
    · have := letter_mono (o.2 p).le
      rw [ha',hb'] at this
      exact absurd q (not_lt.mpr this)

omit hf in
/-- Different itineraries both have a letter after their common word, so they are comparable. -/
lemma comparable {x y : ℝ} (h : itin f x ≠ itin f y) :
    Prec (itin f x) (itin f y) ∨ Prec (itin f y) (itin f x) := by
  classical
  have ex := Function.ne_iff.mp h
  let n := Nat.find ex
  have hn : itin f x n ≠ itin f y n := Nat.find_spec ex
  have common : ∀ i < n, itin f x i = itin f y i := fun i hi => not_not.mp (Nat.find_min ex hi)
  have transfer : itin f x n = none ↔ itin f y n = none := by
    rw [itin_none, itin_none]
    exact exists_congr fun i => and_congr_right fun hi => by rw [common i hi]
  have sx : itin f x n ≠ none := fun e => hn (e.trans (transfer.mp e).symm)
  have sy : itin f y n ≠ none := fun e => hn ((transfer.mpr e).trans e.symm)
  obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp sx
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp sy
  have ab : a ≠ b := fun e => hn (by rw [ha,hb,e])
  have same : cnt (itin f y) n = cnt (itin f x) n := by
    unfold cnt
    congr 1
    exact Finset.filter_congr fun i hi => by rw [common i (Finset.mem_range.mp hi)]
  by_cases p : Even (cnt (itin f x) n) <;> rcases lt_or_gt_of_ne ab with q | q
  · exact .inl ⟨n,a,b,common,ha,hb,.inl ⟨p,q⟩⟩
  · exact .inr ⟨n,b,a,fun i hi => (common i hi).symm,hb,ha,.inl ⟨same ▸ p,q⟩⟩
  · exact .inr ⟨n,b,a,fun i hi => (common i hi).symm,hb,ha,.inr ⟨same ▸ p,q⟩⟩
  · exact .inl ⟨n,a,b,common,ha,hb,.inr ⟨p,q⟩⟩

/-- Step 2, the second sentence of (a). -/
lemma partA' {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hxy : x < y) :
    itin f x = itin f y ∨ Prec (itin f x) (itin f y) := by
  by_cases e : itin f x = itin f y
  · exact .inl e
  · exact .inr ((comparable e).resolve_right fun h => hxy.not_gt (partA hf hy hx h))

lemma peak {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : f x ≤ f (1/2) := by
  rcases le_total x (1/2) with h | h
  · exact hf.up.monotoneOn ⟨hx.1,h⟩ ⟨by norm_num,le_rfl⟩ h
  · exact hf.down.antitoneOn ⟨le_rfl,by norm_num⟩ ⟨h,hx.2⟩ h

/-- Step 3, part (b). -/
lemma partB {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : 1 ≤ n) :
    itin f (f^[n] x) = kneading f ∨ Prec (itin f (f^[n] x)) (kneading f) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have le : f^[m+1] x ≤ f (1/2) := by
    rw [iterate_succ_apply']; exact peak hf (iter_mem hf hx m)
  rcases le.eq_or_lt with e | l
  · exact .inl (by rw [e, kneading])
  · exact partA' hf (iter_mem hf hx _) (hf.maps ⟨by norm_num,by norm_num⟩) l

omit hf in
/-- Deleting `n` letters of an itinerary that has more than `n` letters. -/
lemma deleted {x : ℝ} {n : ℕ} (h : itin f x n ≠ none) :
    (fun i => itin f x (n+i)) = itin f (f^[n] x) := by
  have nc : ∀ i < n, f^[i] x ≠ 1/2 := by
    obtain ⟨a,ha⟩ := Option.ne_none_iff_exists'.mp h
    exact (itin_some ha).1
  ext1 i
  have eq (j : ℕ) : f^[j] (f^[n] x) = f^[n+j] x := by rw [add_comm, iterate_add_apply]
  have iff : (∀ j < n+i, f^[j] x ≠ 1/2) ↔ ∀ j < i, f^[j] (f^[n] x) ≠ 1/2 := by
    constructor
    · intro h j hj; rw [eq]; exact h _ (by omega)
    · intro h j hj
      by_cases hjn : j < n
      · exact nc j hjn
      · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hjn)
        rw [← eq]; exact h k (by omega)
  simp only [itin, iff, eq]

lemma partB' {n : ℕ} (hn : 1 ≤ n) (h : kneading f n ≠ none) :
    (fun i => kneading f (n+i)) = kneading f ∨ Prec (fun i => kneading f (n+i)) (kneading f) := by
  have e : (fun i => kneading f (n+i)) = itin f (f^[n] (f (1/2))) := deleted h
  rw [e]
  exact partB hf (hf.maps ⟨by norm_num,by norm_num⟩) hn
end

/-! ### The quadratic family -/
def q (a x : ℝ) : ℝ := a*x*(1-x)

lemma q_unimodal {a : ℝ} (h0 : 0 < a) (h4 : a ≤ 4) : Unimodal (q a) where
  maps x hx := by
    have := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
    exact ⟨by unfold q; nlinarith, by unfold q; nlinarith [sq_nonneg (x-1/2)]⟩
  cont := by unfold q; fun_prop
  zero := by simp [q]
  one := by simp [q]
  up x hx y hy h := by
    have : 0 < a*((y-x)*(1-x-y)) := mul_pos h0 (mul_pos (by linarith) (by linarith [hx.2,hy.2]))
    unfold q; nlinarith
  down x hx y hy h := by
    have : 0 < a*((y-x)*(x+y-1)) := mul_pos h0 (mul_pos (by linarith) (by linarith [hx.1,hy.1]))
    unfold q; nlinarith

/-- A finite word. -/
def word (l : List Letter) : Word := fun n => l[n]?
/-- The word of one letter without end. -/
def forever (a : Letter) : Word := fun _ => some a
/-- `RL^∞`. -/
def RLs : Word := fun n => if n = 0 then some R else some L

lemma q_half (a : ℝ) : q a (1/2) = a/4 := by unfold q; ring

/-- An orbit that stays on one side has a constant itinerary. -/
lemma constant {f : ℝ → ℝ} {x : ℝ} {c : Letter} (hc : c ≠ C) (h : ∀ n, letter (f^[n] x) = c) :
    itin f x = forever c := by
  ext1 n
  rw [itin_of fun i _ e => hc ((h i).symm.trans (letter_C.mpr e)), h n, forever]

/-- Step 4. The sign of `q_a(v) - 1/2`. -/
lemma second (a : ℝ) : q a (a/4) - 1/2 = -((a-2)*(a^2-2*a-4))/16 := by unfold q; ring

lemma golden {a : ℝ} (ha : 0 < a) :
    (a < 1+√5 ↔ a^2-2*a-4 < 0) ∧ (a = 1+√5 ↔ a^2-2*a-4 = 0) ∧ (1+√5 < a ↔ 0 < a^2-2*a-4) := by
  have s := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have p : (0:ℝ) < √5 := by positivity
  have p1 : 1 < √5 := by rw [Real.lt_sqrt] <;> norm_num
  have e : a^2-2*a-4 = (a-(1+√5))*(a-1+√5) := by nlinarith
  have pos : 0 < a-1+√5 := by linarith
  rw [e]
  refine ⟨?_,?_,?_⟩
  · refine ⟨fun h => mul_neg_of_neg_of_pos (by linarith) pos, fun h => ?_⟩
    by_contra hh
    linarith [mul_nonneg (sub_nonneg.mpr (not_lt.mp hh)) pos.le]
  · rw [mul_eq_zero, or_iff_left pos.ne', sub_eq_zero]
  · rw [mul_pos_iff_of_pos_right pos, sub_pos]

lemma case1 {a : ℝ} (h0 : 0 < a) (h2 : a < 2) : kneading (q a) = forever L := by
  rw [kneading, q_half]
  apply constant (by decide)
  intro n
  have inv : MapsTo (q a) (Icc 0 (a/4)) (Icc 0 (a/4)) := fun x hx => by
    refine ⟨((q_unimodal h0 (by linarith)).maps ⟨hx.1,by linarith [hx.2]⟩).1, ?_⟩
    unfold q; nlinarith [sq_nonneg (x-1/2)]
  have := (inv.iterate n (show a/4 ∈ Icc 0 (a/4) from ⟨by positivity,le_rfl⟩)).2
  exact letter_L.mpr (by linarith)

lemma case2 : kneading (q 2) = word [C] := by
  ext1 n
  rw [kneading, q_half]
  rcases n with _ | n
  · rw [itin_of (by simp)]
    simp [word, letter_C.mpr (show (2/4:ℝ) = 1/2 by norm_num)]
  · rw [itin_none.mpr ⟨0,by omega,by
      rw [itin_of (by simp)]; simp [letter_C.mpr (show (2/4:ℝ) = 1/2 by norm_num)]⟩]
    simp [word]

lemma second_gt {a : ℝ} (h2 : 2 < a) (h : a < 1+√5) : 1/2 < q a (a/4) := by
  have := second a
  have := mul_neg_of_pos_of_neg (show 0 < a-2 by linarith) ((golden (by linarith)).1.mp h)
  linarith
lemma second_lt {a : ℝ} (h2 : 2 < a) (h : 1+√5 < a) : q a (a/4) < 1/2 := by
  have := second a
  have := mul_pos (show 0 < a-2 by linarith) ((golden (by linarith)).2.2.mp h)
  linarith
lemma second_eq : q (1+√5) ((1+√5)/4) = 1/2 := by
  have := second (1+√5)
  rw [(golden (a := 1+√5) (by positivity)).2.1.mp rfl] at this
  linarith

lemma root_gt : (3:ℝ) < 1+√5 := by
  have : (2:ℝ) < √5 := by rw [Real.lt_sqrt] <;> norm_num
  linarith
lemma root_lt : 1+√5 < (4:ℝ) := by
  have : √5 < (3:ℝ) := by rw [Real.sqrt_lt'] <;> norm_num
  linarith

lemma case3 {a : ℝ} (h2 : 2 < a) (h : a < 1+√5) : kneading (q a) = forever R := by
  rw [kneading, q_half]
  apply constant (by decide)
  intro n
  have h4 : a ≤ 4 := (h.trans root_lt).le
  have u := q_unimodal (by linarith) h4
  have g := second_gt h2 h
  -- the interval J = [q_a(v), v]
  have top {x : ℝ} : q a x ≤ a/4 := by unfold q; nlinarith [sq_nonneg (x-1/2)]
  have inv : MapsTo (q a) (Icc (q a (a/4)) (a/4)) (Icc (q a (a/4)) (a/4)) := fun x hx =>
    ⟨u.down.antitoneOn ⟨by linarith [hx.1],by linarith [hx.2]⟩ ⟨by linarith,by linarith⟩ hx.2, top⟩
  have := (inv.iterate n (show a/4 ∈ Icc (q a (a/4)) (a/4) from ⟨top,le_rfl⟩)).1
  exact letter_R.mpr (by linarith)

lemma case4 : kneading (q (1+√5)) = word [R,C] := by
  have r := root_gt
  have l0 : letter ((1+√5)/4) = R := letter_R.mpr (by linarith)
  have n0 : (1+√5)/4 ≠ 1/2 := fun e => by linarith
  have i1 : itin (q (1+√5)) ((1+√5)/4) 1 = some C := by
    rw [itin_of (by intro i hi; obtain rfl : i = 0 := by omega
                    exact n0), iterate_one, second_eq, letter_C.mpr rfl]
  ext1 n
  rw [kneading, q_half]
  match n with
  | 0 => rw [itin_of (by simp), iterate_zero_apply, l0]; rfl
  | 1 => rw [i1]; rfl
  | n+2 => rw [itin_none.mpr ⟨1,by omega,i1⟩]; rfl

lemma case5 {a : ℝ} (h : 1+√5 < a) :
    kneading (q a) 0 = some R ∧ kneading (q a) 1 = some L := by
  have r := root_gt
  rw [kneading, q_half]
  have n0 : a/4 ≠ 1/2 := fun e => by linarith
  constructor
  · rw [itin_of (by simp), iterate_zero_apply, letter_R.mpr (by linarith)]
  · rw [itin_of (by intro i hi; obtain rfl : i = 0 := by omega
                    exact n0), iterate_one, letter_L.mpr (second_lt (by linarith) h)]

/-- Step 5. The third image of the middle passes through the middle. -/
lemma case6 : ∃ a, 1+√5 < a ∧ a < 4 ∧ kneading (q a) = word [R,L,C] := by
  let u : ℝ → ℝ := fun a => (q a)^[3] (1/2)
  have ue (a : ℝ) : u a = q a (q a (a/4)) := by simp only [u, iterate_succ_apply, iterate_zero_apply, q_half]
  have cu : Continuous u := by simp only [funext ue, q]; fun_prop
  have u1 : 1/2 < u (1+√5) := by rw [ue, second_eq, q_half]; linarith [root_gt]
  have u4 : u 4 = 0 := by rw [ue]; norm_num [q]
  obtain ⟨a,⟨l,r⟩,ha⟩ := intermediate_value_Icc' root_lt.le cu.continuousOn
    (show (1/2:ℝ) ∈ Icc (u 4) (u (1+√5)) from ⟨by rw [u4]; norm_num,u1.le⟩)
  have l' : 1+√5 < a := lt_of_le_of_ne l fun e => by rw [← e] at ha; exact u1.ne' ha
  have r' : a < 4 := lt_of_le_of_ne r fun e => by rw [e,u4] at ha; norm_num at ha
  refine ⟨a,l',r',?_⟩
  obtain ⟨k0,k1⟩ := case5 l'
  have k2 : kneading (q a) 2 = some C := by
    have n : ∀ i < 2, (q a)^[i] (q a (1/2)) ≠ 1/2 := by
      intro i hi e
      have := letter_C.mpr e
      interval_cases i
      · rw [(itin_some k0).2] at this; exact absurd this (by decide)
      · rw [(itin_some k1).2] at this; exact absurd this (by decide)
    rw [kneading, itin_of n, ← iterate_succ_apply]
    exact congrArg some (letter_C.mpr ha)
  ext1 n
  match n with
  | 0 => rw [k0]; rfl
  | 1 => rw [k1]; rfl
  | 2 => rw [k2]; rfl
  | n+3 => rw [kneading, itin_none.mpr ⟨2,by omega,k2⟩]; rfl

lemma case7 : kneading (q 4) = RLs := by
  have q1 : q 4 (4/4) = 0 := by norm_num [q]
  have q0 : q 4 0 = 0 := by norm_num [q]
  have z (n : ℕ) : (q 4)^[n+1] (4/4) = 0 := by
    induction n with
    | zero => exact q1
    | succ n ih => rw [iterate_succ_apply', ih, q0]
  have no (n : ℕ) : (q 4)^[n] (4/4) ≠ 1/2 := by
    cases n with
    | zero => norm_num
    | succ n => rw [z]; norm_num
  ext1 n
  rw [kneading, q_half, itin_of fun i _ => no i]
  cases n with
  | zero => rw [iterate_zero_apply, letter_R.mpr (by norm_num)]; rfl
  | succ n => rw [z, letter_L.mpr (by norm_num)]; simp [RLs]

/-- Step 6. All pairs of the six sequences are ordered as listed. -/
lemma chain : List.Pairwise Prec
    [forever L, word [C], forever R, word [R,C], word [R,L,C], RLs] := by
  have at0 {s t : Word} {a b : Letter} (hs : s 0 = some a) (ht : t 0 = some b) (h : a < b) :
      Prec s t := ⟨0,a,b,by simp,hs,ht,.inl ⟨by simp [cnt],h⟩⟩
  have at1 {s t : Word} {a b : Letter} (h0 : s 0 = some R) (h0' : t 0 = some R)
      (hs : s 1 = some a) (ht : t 1 = some b) (h : b < a) : Prec s t := by
    refine ⟨1,a,b,fun i hi => ?_,hs,ht,.inr ⟨?_,h⟩⟩
    · obtain rfl : i = 0 := by omega
      rw [h0,h0']
    · rw [cnt_succ, h0]; simp [cnt]
  have last : Prec (word [R,L,C]) RLs := by
    refine ⟨2,C,L,fun i hi => ?_,rfl,rfl,.inr ⟨?_,by decide⟩⟩
    · interval_cases i <;> rfl
    · exact (by decide : ¬Even (cnt (word [R,L,C]) 2))
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, IsEmpty.forall_iff, implies_true, List.Pairwise.nil, and_true]
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_⟩,last⟩
  all_goals first
    | exact at0 rfl rfl (by decide)
    | exact at1 rfl rfl rfl rfl (by decide)

/-- `top.dynamics.kneading.proof`. Parts (a), (b) and (c). -/
theorem cert :
    (∀ f, Unimodal f →
      (∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
        (Prec (itin f x) (itin f y) → x < y) ∧
        (x < y → itin f x = itin f y ∨ Prec (itin f x) (itin f y))) ∧
      (∀ x ∈ Icc (0:ℝ) 1, ∀ n ≥ 1,
        itin f (f^[n] x) = kneading f ∨ Prec (itin f (f^[n] x)) (kneading f)) ∧
      (∀ n ≥ 1, kneading f n ≠ none → (fun i => kneading f (n+i)) = kneading f ∨
        Prec (fun i => kneading f (n+i)) (kneading f))) ∧
    (∀ a, 0 < a → a ≤ 4 → Unimodal (q a) ∧
      (a < 2 → kneading (q a) = forever L) ∧
      (a = 2 → kneading (q a) = word [C]) ∧
      (2 < a → a < 1+√5 → kneading (q a) = forever R) ∧
      (a = 1+√5 → kneading (q a) = word [R,C]) ∧
      (1+√5 < a → kneading (q a) 0 = some R ∧ kneading (q a) 1 = some L)) ∧
    (∃ a, 1+√5 < a ∧ a < 4 ∧ kneading (q a) = word [R,L,C]) ∧
    kneading (q 4) = RLs ∧
    List.Pairwise Prec [forever L, word [C], forever R, word [R,C], word [R,L,C], RLs] :=
  ⟨fun _ hf => ⟨fun _ hx _ hy => ⟨partA hf hx hy, partA' hf hx hy⟩,
      fun _ hx _ hn => partB hf hx hn, fun _ hn h => partB' hf hn h⟩,
    fun _ h0 h4 => ⟨q_unimodal h0 h4, case1 h0, fun e => e ▸ case2, case3,
      fun e => e ▸ case4, case5⟩,
    case6, case7, chain⟩
end Arche.Lessons.IntervalAndLattices.Kneading
