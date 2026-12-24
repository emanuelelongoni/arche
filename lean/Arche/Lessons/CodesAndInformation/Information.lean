import Mathlib

namespace Arche.Lessons.CodesAndInformation.Information
open Finset Real
noncomputable section
-- Local finite probability and entropy lemmas adapted from FiniteChance/Space
-- and FiniteChance/Entropy, retaining just the bounds used below.
section
variable {Ω : Type} [Fintype Ω]

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

variable (p : Law Ω)
def E (X : Ω → ℝ) := ∑ i, X i * p.w i

lemma const (a : ℝ) : E p (fun _ => a) = a := by
  simp [E, ← mul_sum, p.total]
end
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

def info (x : ℝ) := -log x / log 2
lemma two : 0 < log 2 := log_pos (by norm_num)

theorem gibbs (p : Law Ω) (q : Ω → ℝ) (hq : ∀ i, 0 ≤ q i)
    (ht : ∑ i, q i ≤ 1) (hp : ∀ i, 0 < p.w i → 0 < q i) :
    E p (fun i => info (p.w i)) ≤ E p (fun i => info (q i)) := by
  let r i := if p.w i = 0 then 1 else q i / p.w i
  have hr (i) : 0 < r i := by
    unfold r
    split
    · norm_num
    · rename_i h
      exact div_pos (hp i ((p.pos i).lt_of_ne (Ne.symm h))) ((p.pos i).lt_of_ne (Ne.symm h))
  have hm : ∀ i ∈ univ, r i ∈ Set.Ioi (0 : ℝ) := fun i _ => hr i
  have hw : ∀ i ∈ univ, 0 ≤ p.w i := fun i _ => p.pos i
  let a := ∑ i, p.w i • r i
  have ha : 0 < a := by
    apply sum_pos'
    · intro i _
      exact mul_nonneg (p.pos i) (hr i).le
    by_contra! h
    have z : ∑ i, p.w i = 0 := sum_eq_zero fun i hi => by
      by_contra hn
      exact (mul_pos ((p.pos i).lt_of_ne (Ne.symm hn)) (hr i)).not_ge (h i hi)
    linarith [p.total]
  have b : ∀ i ∈ univ, p.w i • r i ≤ q i := by
    intro i _
    simp only [smul_eq_mul, r]
    split
    · rename_i h
      simpa [h] using hq i
    · rename_i h
      exact (mul_div_cancel₀ _ h).le
  have ab : a ≤ 1 := (sum_le_sum b).trans ht
  have j := strictConcaveOn_log_Ioi.concaveOn.le_map_sum hw p.total hm
  have d : (E p (fun i => info (p.w i)) - E p (fun i => info (q i))) * log 2 =
      ∑ i, p.w i • log (r i) := by
    rw [E, E, ← sum_sub_distrib, sum_mul]
    apply sum_congr rfl
    intro i _
    by_cases h : p.w i = 0
    · simp [h]
    have k := hp i ((p.pos i).lt_of_ne (Ne.symm h))
    simp only [info, smul_eq_mul, r, ite_eq_right h, log_div k.ne' h]
    field_simp [two.ne']
    ring
  have l := log_nonpos ha.le ab
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (d.le.trans (j.trans l)) two)

def mass (p : Law Ω) (X : Ω → α) (x : α) := ∑ i, if X i = x then p.w i else 0
variable (p : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ)
omit [Fintype α] in
lemma nn (x) : 0 ≤ mass p X x := sum_nonneg fun i _ => by split <;> simp [p.pos]
lemma group (g : α → ℝ) : ∑ x, g x * mass p X x = E p (fun i => g (X i)) := by
  simp only [mass, mul_sum]
  rw [sum_comm]
  simp [mul_ite, E]
def law : Law α where
  w := mass p X
  pos := nn p X
  total := by simpa using (group p X (fun _ => 1)).trans (const p 1)
def H := E p fun i => info (mass p X (X i))
def pair (i : Ω) := (X i, Y i)
def C := H p (pair X Y) - H p Y

lemma dec {a b : ℝ} (ha : 0 < a) (hb : a ≤ b) : info b ≤ info a :=
  div_le_div_of_nonneg_right (neg_le_neg (log_le_log ha hb)) two.le

omit [Fintype α] in
lemma atom (i) (hi : 0 < p.w i) : 0 < mass p X (X i) := by
  apply lt_of_lt_of_le hi
  unfold mass
  convert single_le_sum (f := fun j => if X j = X i then p.w j else 0)
    (fun j _ => by split <;> simp [p.pos]) (mem_univ i) using 1
  simp

omit [Fintype α] [Fintype β] in
lemma refineMass (h : ∀ i j, X i = X j → Y i = Y j) (i) :
    mass p X (X i) ≤ mass p Y (Y i) := by
  apply sum_le_sum
  intro j _
  by_cases e : X j = X i
  · simp [e, h j i e]
  · simp [e]
    split <;> simp [p.pos]

omit [Fintype α] [Fintype β] in
lemma compare (h : ∀ i j, X i = X j → Y i = Y j) : H p Y ≤ H p X := by
  apply sum_le_sum
  intro i _
  rcases (p.pos i).eq_or_lt with e|e
  · simp [← e]
  exact mul_le_mul_of_nonneg_right (dec (atom p X i e) (refineMass p X Y h i)) e.le

lemma trivialH : H p (fun _ => ()) = 0 := by simp [H, mass, p.total, info, E]
omit [Fintype α] [Fintype β] in
lemma same (h : ∀ i j, X i = X j ↔ Y i = Y j) : H p X = H p Y :=
  le_antisymm (compare p Y X fun i j => (h i j).mpr) (compare p X Y fun i j => (h i j).mp)

lemma logProduct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    info (a*b) = info a + info b := by rw [info, log_mul ha.ne' hb.ne', neg_add, add_div]; rfl

theorem joint : C p X Y ≤ H p X := by
  let q (z : α × β) := mass p X z.1 * mass p Y z.2
  have t : ∑ z, q z = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q, ← mul_sum, ← sum_mul]
    change (∑ x, (law p X).w x) * (∑ y, (law p Y).w y) = 1
    rw [Law.total, Law.total, one_mul]
  have pos : ∀ z, 0 < (law p (pair X Y)).w z → 0 < q z := by
    rintro ⟨x,y⟩ h
    apply mul_pos
    · refine h.trans_le (sum_le_sum ?_)
      intro i _
      simp [pair]
      split_ifs <;> first | exact p.pos i | grind
    · refine h.trans_le (sum_le_sum ?_)
      intro i _
      simp [pair]
      split_ifs <;> first | exact p.pos i | grind
  have g := gibbs (law p (pair X Y)) q (fun z => mul_nonneg (nn p X _) (nn p Y _)) t.le pos
  have e : E (law p (pair X Y)) (fun z => info (q z)) = H p X + H p Y := by
    change ∑ z, info (q z) * mass p (pair X Y) z = _
    rw [group, H, H, E, E, E, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases (p.pos i).eq_or_lt with h|h
    · simp [← h]
    rw [← add_mul, ← logProduct (atom p X i h) (atom p Y i h)]
    rfl
  have l : E (law p (pair X Y)) (fun i => info ((law p (pair X Y)).w i)) =
      H p (pair X Y) := group p _ _
  rw [e, l] at g
  exact sub_le_iff_le_add.mpr g

def given (y : β) : Law Ω :=
  if h : 0 < mass p Y y then
    { w := fun i => (if Y i = y then p.w i else 0) / mass p Y y
      pos := fun i => div_nonneg (by split <;> simp [p.pos]) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else p

omit [Fintype α] in
/-- prob.codes.information.proof (a). Expand joint masses on each positive fiber. -/
theorem splitH : C p X Y = ∑ y ∈ univ, H (given p Y y) X * mass p Y y := by
  rw [C, H, H, E, E, ← sum_sub_distrib]
  simp only [H, E, sum_mul]
  rw [sum_comm (s := (univ : Finset β))]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (Y i)]
  · rcases (p.pos i).eq_or_lt with e|e
    · unfold given; split <;> simp [← e]
    have a := atom p Y i e
    have b := atom p (pair X Y) i e
    have m : mass (given p Y (Y i)) X (X i) =
        mass p (pair X Y) (X i,Y i) / mass p Y (Y i) := by
      rw [given, dite_eq_left a]
      simp only [mass, pair, Prod.mk.injEq, sum_div]
      apply sum_congr rfl
      intro j _
      split_ifs <;> simp_all
    rw [m, given, dite_eq_left a]
    simp only [ite_true, pair, info]
    change 0 < mass p (pair X Y) (X i,Y i) at b
    rw [log_div b.ne' a.ne']
    field_simp [a.ne', two.ne']
    ring
  · intro y _ h
    by_cases k : 0 < mass p Y y
    · simp [given, k, Ne.symm h]
    · rw [le_antisymm (le_of_not_gt k) (nn p Y y), mul_zero]
  · simp

theorem more : C p X (pair Y Z) ≤ C p X Y := by
  have e : C p X (pair Y Z) = C p (pair X Z) Y - C p Z Y := by
    have a := same p (pair X (pair Y Z)) (pair (pair X Z) Y)
      (by simp [pair]; tauto)
    have b := same p (pair Y Z) (pair Z Y) (by simp [pair, and_comm])
    unfold C
    rw [a,b]
    ring
  rw [e, splitH, splitH, splitH, ← sum_sub_distrib]
  apply sum_le_sum
  intro y _
  rw [← sub_mul]
  exact mul_le_mul_of_nonneg_right (joint (given p Y y) X Z) (nn p Y y)

omit [Fintype α] in
/-- prob.codes.information.proof (a). Telescope the entropies of successive prefixes. -/
theorem chain (V : ℕ → Ω → α) (n : ℕ) :
    H p (fun i (j : Fin n) => V j i) =
    ∑ k ∈ range n, C p (V k) (fun i (j : Fin k) => V j i) := by
  induction n with
  | zero =>
    rw [sum_range_zero, ← trivialH p]
    exact same p _ _ (by simp [funext_iff])
  | succ n ih =>
    rw [sum_range_succ, ← ih, C, add_sub_cancel]
    apply same
    intro i j
    simp only [pair, Prod.mk.injEq, funext_iff]
    constructor
    · exact fun h => ⟨h (Fin.last n), fun k => h k.castSucc⟩
    · rintro ⟨a,b⟩ k
      exact Fin.lastCases a b k

/-- prob.codes.information.proof (b). A deterministic observation adds no entropy. -/
theorem processing (f : β → γ) : C p X Y ≤ C p X (f ∘ Y) := by
  have h := more p X (f ∘ Y) Y
  unfold C at *
  rw [same p (pair (f ∘ Y) Y) Y (by simp [pair]; grind),
    same p (pair X (pair (f ∘ Y) Y)) (pair X Y) (by simp [pair]; grind)] at h
  exact h

private lemma limited (s : Finset α) (n : ℕ) (hn : 0 < n) (size : #s ≤ n)
    (hs : ∀ i, 0 < p.w i → X i ∈ s) : H p X ≤ log n / log 2 := by
  let q (x : α) := if x ∈ s then (n : ℝ)⁻¹ else 0
  have t : ∑ x, q x ≤ 1 := by
    have e : ∑ x, q x = (#s : ℝ) / n := by simp [q, div_eq_mul_inv]
    rw [e, div_le_one (by positivity)]
    exact_mod_cast size
  have pos (x) (hx : 0 < mass p X x) : 0 < q x := by
    by_cases h : x ∈ s
    · simp [q,h,hn]
    exfalso
    apply hx.not_ge
    apply sum_nonpos
    intro i _
    split
    · next e => exact le_of_not_gt fun hi => h (e ▸ hs i hi)
    · exact le_rfl
  have d := gibbs (law p X) q (fun x => by unfold q; split <;> positivity) t pos
  change (∑ x, info (mass p X x) * mass p X x) ≤ ∑ x, info (q x) * mass p X x at d
  rw [group, group] at d
  apply d.trans_eq
  rw [← const p (log n / log 2)]
  apply sum_congr rfl
  intro i _
  rcases (p.pos i).eq_or_lt with e|e
  · simp [← e]
  simp [q, hs i e, info]

def errorBit (U : Ω → α) (i : Ω) : Bool := decide (X i ≠ U i)
def binaryH (e : ℝ) := info e * e + info (1-e) * (1-e)

/-- prob.codes.information.proof (c), with guesses in the same alphabet. -/
theorem fano (f : β → α) (m : ℕ) (hm : 2 ≤ m) (size : Fintype.card α ≤ m) :
    let e := mass p (errorBit X (f ∘ Y)) true
    C p X Y ≤ binaryH e + e * (log (m-1 : ℕ) / log 2) := by
  let U := f ∘ Y
  let B := errorBit X U
  let T := pair B U
  let L := log (m-1 : ℕ) / log 2
  have chainE : C p X U = C p B U + C p X T := by
    have eq := same p (pair X T) (pair X U) (by
      intro i j
      simp only [T, pair, B, errorBit, Prod.mk.injEq]
      grind)
    unfold C
    rw [eq]
    unfold T
    ring
  have bit : H p B = binaryH (mass p B true) := by
    have h : ∑ b, mass p B b = 1 := (law p B).total
    rw [Fintype.sum_bool] at h
    have e : mass p B false = 1 - mass p B true := by linarith
    rw [← show ∑ b, info (mass p B b) * mass p B b = H p B from group p B _, Fintype.sum_bool, e]
    rfl
  have rest : C p X T ≤ mass p B true * L := by
    rw [splitH, Fintype.sum_prod_type, Fintype.sum_bool]
    have total : ∑ z, mass p T (true,z) = mass p B true := by
      unfold mass
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      by_cases h : B i = true <;> simp [T, pair, h]
    rw [← total, sum_mul, ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    have fiber (b : Bool) (i) (hi : 0 < (given p T (b,z)).w i)
        (h : 0 < mass p T (b,z)) : (X i ≠ z) ↔ b = true := by
      have e : T i = (b,z) := by
        by_contra ne
        simp [given,h,ne] at hi
      simp only [T, pair, Prod.mk.injEq] at e
      rw [← e.1, ← e.2]
      simp [B,errorBit]
    have good : H (given p T (false,z)) X * mass p T (false,z) ≤ 0 := by
      rcases (nn p T (false,z)).eq_or_lt with h|h
      · simp [← h]
      have a := limited (given p T (false,z)) X {z} 1 (by decide) (by simp)
        (fun i hi => by simpa using fiber false i hi h)
      simp at a
      exact mul_nonpos_of_nonpos_of_nonneg a h.le
    apply (add_le_of_nonpos_right good).trans
    rw [mul_comm _ L]
    rcases (nn p T (true,z)).eq_or_lt with h|h
    · simp [← h]
    apply mul_le_mul_of_nonneg_right _ h.le
    apply limited _ _ (univ.erase z) _ (by omega)
    · simp only [card_erase_of_mem (mem_univ z), card_univ]
      omega
    · intro i hi
      exact mem_erase.mpr ⟨(fiber true i hi h).mpr rfl, mem_univ _⟩
  apply (processing p X Y f).trans
  rw [show C p X (f ∘ Y) = _ from chainE]
  exact add_le_add ((joint p B U).trans_eq bit) rest
end
end Arche.Lessons.CodesAndInformation.Information
