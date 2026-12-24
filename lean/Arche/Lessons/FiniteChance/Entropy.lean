import Mathlib
import Arche.Lessons.FiniteChance.Space

noncomputable section
namespace Arche.Lessons.FiniteChance.Entropy
open Space Finset Real
open scoped Classical
variable {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]

def info (x : ℝ) := -log x / log 2
lemma two : 0 < log 2 := log_pos (by norm_num)

/-- prob.finite.entropy.proof, step 1 on the positive support. -/
theorem gibbs (p : Law Ω) (q : Ω → ℝ) (hq : ∀ i, 0 ≤ q i)
    (ht : ∑ i, q i ≤ 1) (hp : ∀ i, 0 < p.w i → 0 < q i) :
    E p (fun i => info (p.w i)) ≤ E p (fun i => info (q i)) ∧
    (E p (fun i => info (p.w i)) = E p (fun i => info (q i)) ↔ p.w = q) := by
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
  refine ⟨sub_nonpos.mp (nonpos_of_mul_nonpos_left (d.le.trans (j.trans l)) two), ?_⟩
  constructor
  · intro e
    rw [e, sub_self, zero_mul] at d
    have la : log a = 0 := le_antisymm l (d.trans_le j)
    have a1 : a = 1 := by rw [← exp_log ha, la, exp_zero]
    have eq := (strictConcaveOn_log_Ioi.map_sum_eq_iff' hw p.total hm).mp (la.trans d)
    have be := (sum_eq_sum_iff_of_le b).mp (le_antisymm (sum_le_sum b) (ht.trans_eq a1.symm))
    funext i
    rw [← be i (mem_univ i)]
    by_cases h : p.w i = 0
    · simp [h]
    · have u : r i = a := eq i (mem_univ i) h
      simp [u, a1]
  · intro e
    rw [e]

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

/-- prob.finite.entropy.proof (a), with the alphabet padded to n values. -/
theorem bounds [Nonempty α] :
    0 ≤ H p X ∧ H p X ≤ log (Fintype.card α) / log 2 ∧
    (H p X = log (Fintype.card α) / log 2 ↔ mass p X = (uniform α).w) := by
  have g := gibbs (law p X) (uniform α).w (uniform α).pos (uniform α).total.le
    (fun _ _ => by simp [uniform]; positivity)
  have e : E (law p X) (fun i => info ((law p X).w i)) = H p X := group p X _
  have u : E (law p X) (fun i => info ((uniform α).w i)) = log (Fintype.card α) / log 2 := by
    simp [uniform, info, const]
  rw [e, u] at g
  exact ⟨(trivialH p).symm.trans_le (compare p X _ (by simp)), g⟩

omit [Fintype α] [Fintype β] in
lemma same (h : ∀ i j, X i = X j ↔ Y i = Y j) : H p X = H p Y :=
  le_antisymm (compare p Y X fun i j => (h i j).mpr) (compare p X Y fun i j => (h i j).mp)

lemma logProduct {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    info (a*b) = info a + info b := by rw [info, log_mul ha.ne' hb.ne', neg_add, add_div]; rfl

/-- prob.finite.entropy.proof (b), including the equality criterion. -/
theorem joint : 0 ≤ C p X Y ∧ C p X Y ≤ H p X ∧
    (C p X Y = H p X ↔ ∀ x y, mass p (pair X Y) (x,y) = mass p X x * mass p Y y) := by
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
  refine ⟨sub_nonneg.mpr (compare p _ _ (by simp [pair])), sub_le_iff_le_add.mpr g.1, ?_⟩
  rw [C, sub_eq_iff_eq_add, g.2, funext_iff, Prod.forall]
  rfl

def given (y : β) : Law Ω :=
  if h : 0 < mass p Y y then
    { w := fun i => (if Y i = y then p.w i else 0) / mass p Y y
      pos := fun i => div_nonneg (by split <;> simp [p.pos]) h.le
      total := by rw [← sum_div]; exact div_self h.ne' }
  else p

omit [Fintype α] in
lemma splitH : C p X Y = ∑ y ∈ univ, H (given p Y y) X * mass p Y y := by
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

/-- prob.finite.entropy.proof (c), by averaging the conditional joint bound. -/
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
  exact mul_le_mul_of_nonneg_right (joint (given p Y y) X Z).2.1 (nn p Y y)

def supp := univ.filter (fun x => 0 < mass p X x)

/-- prob.finite.entropy.proof (a), counting only outcomes of positive mass. -/
theorem supportBound (n : ℕ) (h : #(supp p X) ≤ n) :
    0 ≤ H p X ∧ H p X ≤ log n / log 2 ∧
    (H p X = log n / log 2 ↔ #(supp p X) = n ∧
      ∀ x ∈ supp p X, mass p X x = (n:ℝ)⁻¹) := by
  have t : ∑ x, mass p X x = 1 := (law p X).total
  have ne : (supp p X).Nonempty := by
    by_contra! e
    have z (x) : mass p X x = 0 := by
      by_contra a
      have m : x ∈ supp p X := mem_filter.mpr ⟨mem_univ _,(nn p X x).lt_of_ne (Ne.symm a)⟩
      simp [e] at m
    simp [z] at t
  have hn := ne.card_pos.trans_le h
  have r : 0 < (n:ℝ) := by exact_mod_cast hn
  let q x := if x ∈ supp p X then (n:ℝ)⁻¹ else 0
  have s : ∑ x, q x = (#(supp p X):ℝ) / n := by
    simp [q, div_eq_mul_inv]
  have g := gibbs (law p X) q (fun x => by unfold q; split <;> positivity)
    (s.trans_le ((div_le_one r).mpr (by exact_mod_cast h)))
    (fun x hx => by
      have m : x ∈ supp p X := mem_filter.mpr ⟨mem_univ _,hx⟩
      simp [q,m,r])
  have e : E (law p X) (fun i => info ((law p X).w i)) = H p X := group p X _
  have u : E (law p X) (fun i => info (q i)) = log n / log 2 := by
    rw [← const (law p X) (log n / log 2)]
    apply sum_congr rfl
    intro x _
    change info (q x) * mass p X x = _ * mass p X x
    rcases (nn p X x).eq_or_lt with a|a
    · simp [← a]
    have m : x ∈ supp p X := mem_filter.mpr ⟨mem_univ _,a⟩
    simp [q,m,info]
  rw [e,u] at g
  refine ⟨(trivialH p).symm.trans_le (compare p X _ (by simp)),g.1,?_⟩
  rw [g.2]
  change mass p X = q ↔ _
  constructor
  · intro a
    rw [← a,t] at s
    exact ⟨by exact_mod_cast (div_eq_one_iff_eq r.ne').mp s.symm,
      fun x hx => by rw [a]; simp [q,hx]⟩
  · rintro ⟨_,a⟩
    funext x
    by_cases m : x ∈ supp p X
    · simp [q,m,a x m]
    have z : mass p X x ≤ 0 := by simpa [supp] using m
    simp [q,m,le_antisymm z (nn p X x)]
end Arche.Lessons.FiniteChance.Entropy
