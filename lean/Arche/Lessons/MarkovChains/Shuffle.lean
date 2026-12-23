import Mathlib

namespace Arche.Lessons.MarkovChains.Shuffle
open List
noncomputable section
variable {α : Type} {n k : ℕ}

-- Unnormalised sums. Each branch has weight one out of n.
def S {β : Type} (l : List β) (f : β → ℝ) := (l.map f).sum
def ins (a : α) (f : List α → ℝ) (l : List α) := S (permutations'Aux a l) f
def step (f : List α → ℝ) : List α → ℝ
  | [] => 0
  | a :: l => ins a f l
def allOrders (d : List α) (f : List α → ℝ) := S d.permutations' f

lemma flat {β γ : Type} (l : List β) (g : β → List γ) (f : γ → ℝ) :
    S (l.flatMap g) f = S l (fun x => S (g x) f) := by
  induction l <;> simp_all [S]

lemma plus {β : Type} (l : List β) (f g : β → ℝ) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => simp [S]
  | cons a l ih => unfold S at *; simp only [map_cons,sum_cons]; rw [ih]; ring

-- All orders arise by inserting the new card in each possible slot.
lemma grow (a : α) (d : List α) (f : List α → ℝ) :
    allOrders (a::d) f = allOrders d (ins a f) := flat _ _ _

lemma splitSlot (a b : α) (l : List α) (f : List α → ℝ) :
    ins a f (b::l) = f (a::b::l) + ins a (fun t => f (b::t)) l := by
  simp [ins,S,permutations'Aux,Function.comp_def]

-- One slot leaves a on top. In the others insert a then the previous
-- top b, or equivalently b then a, by enumerating the same two slots.
lemma interchange (a : α) (f : List α → ℝ) (l : List α) :
    ins a (step f) l = ins a f l + step (ins a f) l := by
  cases l with
  | nil => simp [ins,S,step,permutations'Aux]
  | cons b l =>
    rw [splitSlot,step,step]
    congr 1
    change S (permutations'Aux a l) (fun t => S (permutations'Aux b t) f) =
      S (permutations'Aux b l) (fun t => S (permutations'Aux a t) f)
    rw [← flat,← flat]
    exact ((perm_permutations'Aux_comm a b l).map f).sum_eq

lemma preserves (d : List α) (f : List α → ℝ) :
    allOrders d (step f) = d.length * allOrders d f := by
  induction d generalizing f with
  | nil => simp [allOrders,S,permutations',step]
  | cons a d ih =>
    rw [grow,grow,show ins a (step f) = fun l => ins a f l + step (ins a f) l from
      funext (interchange a f)]
    unfold allOrders at *
    rw [plus,ih]
    simp only [length_cons,Nat.cast_add,Nat.cast_one]
    ring

-- Remaining stages, in order of their numbers of successful slots.
def wait (n r : ℕ) (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => (n-r:ℝ)*wait n r g k + r*g k

def tail (n : ℕ) : List ℕ → ℕ → ℝ
  | [] => fun _ => 0
  | r::rs => wait n r (tail n rs)

lemma swapWait (n r s : ℕ) (g : ℕ → ℝ) :
    wait n r (wait n s g) = wait n s (wait n r g) := by
  have inv (k) : ((r:ℝ)-s)*wait n r (wait n s g) k =
      r*wait n s g k - s*wait n r g k := by
    induction k with
    | zero => simp [wait]
    | succ k ih =>
      simp only [wait]
      linear_combination ((n:ℝ)-r)*ih
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [wait,← ih]
    linear_combination -(inv k)

lemma reorder (n : ℕ) {l m : List ℕ} (h : l.Perm m) : tail n l = tail n m := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp only [tail,ih]
  | swap a b l => exact swapWait n b a _
  | trans _ _ ha hb => exact ha.trans hb

-- With r kinds still missing, r of the n draws reduce that number.
-- The union bound counts each unfinished history at most once per missing kind.
def stages (r : ℕ) := ((range r).map Nat.succ).reverse

lemma stagesStep (r : ℕ) : stages (r+1) = (r+1)::stages r := by
  simp [stages,List.range_succ]

lemma coupon (r : ℕ) (hr : r ≤ n) (k : ℕ) :
    0 ≤ tail n (stages r) k ∧ tail n (stages r) k ≤ r*((n:ℝ)-1)^k := by
  induction k generalizing r with
  | zero =>
    cases r with
    | zero => simp [stages,tail]
    | succ r => simp [stagesStep,tail,wait]
  | succ k ih =>
    cases r with
    | zero => simp [stages,tail]
    | succ r =>
      have a := ih (r+1) hr
      have b := ih r (by omega)
      have p : 0 ≤ (n:ℝ)-↑(r+1) := sub_nonneg.mpr (by exact_mod_cast hr)
      rw [stagesStep,tail,wait]
      rw [stagesStep,tail] at a
      refine ⟨add_nonneg (mul_nonneg p a.1) (mul_nonneg (by positivity) b.1),?_⟩
      apply (add_le_add (mul_le_mul_of_nonneg_left a.2 p)
        (mul_le_mul_of_nonneg_left b.2 (Nat.cast_nonneg (r+1) : (0:ℝ) ≤ _))).trans_eq
      push_cast
      rw [pow_succ]
      ring

def block (p d : List α) (f : List α → ℝ) :=
  allOrders d (fun l => f (p ++ l))

-- Split the insertion slots before the end of p from the slots in the
-- random suffix. The latter together give all orders of the enlarged suffix.
lemma pushBound (a : α) (p d : List α) (f : List α → ℝ) (X : ℝ)
    (fail : ∀ q : List α, q.Perm (a::p) → block q d f ≤ X) :
    block (a::p) d (step f) ≤ p.length * X + block p (a::d) f := by
  induction p generalizing f with
  | nil =>
    simp only [length_nil,Nat.cast_zero,zero_mul,zero_add,block,cons_append,nil_append,step,grow]
    exact le_rfl
  | cons b p ih =>
    let g := fun l => f (b::l)
    have h := ih g (fun q hq => fail (b::q) ((hq.cons b).trans (Perm.swap a b p)))
    have eq : block (a::b::p) d (step f) =
        block (a::b::p) d f + block (a::p) d (step g) := by
      simp only [block,allOrders,cons_append,step,splitSlot,g,plus]
    rw [eq]
    apply (add_le_add (fail _ (Perm.refl _)) h).trans_eq
    change X + (_ + block (b::p) (a::d) f) = _
    rw [length_cons]
    push_cast
    ring

lemma boundAll (d : List α) (f : List α → ℝ) (M : ℝ) (hf : ∀ l, l.Perm d → f l ≤ M) :
    allOrders d f ≤ d.length.factorial * M := by
  have aux (l : List (List α)) (h : ∀ x ∈ l, f x ≤ M) : S l f ≤ l.length * M := by
    induction l with
    | nil => simp [S]
    | cons a l ih =>
      change f a + S l f ≤ _
      rw [length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      exact add_le_add (ih fun x hx => h x (by simp [hx])) (h a (by simp))
  have len := (permutations_perm_permutations' d).length_eq
  rw [length_permutations] at len
  rw [len]
  exact aux _ fun x hx => hf x (mem_permutations'.mp hx)

def paths (f : List α → ℝ) : ℕ → List α → ℝ
  | 0 => f
  | t+1 => step (paths f t)

lemma stopped (d : List α) (f : List α → ℝ) (h : allOrders d f = 0) (t : ℕ) :
    allOrders d (paths f t) = 0 := by
  induction t with
  | zero => exact h
  | succ t ih => rw [paths,preserves,ih,mul_zero]

def schedule (p d : List α) := range' (d.length+1) p.length

lemma live (p d : List α) (n : ℕ) (len : p.length + d.length = n)
    (f : List α → ℝ) (h : allOrders (p++d) f = 0)
    (M : ℝ) (small : ∀ l, l.Perm (p++d) → f l ≤ M) (k : ℕ) :
    block p d (paths f k) ≤ d.length.factorial * tail n (schedule p d) k * M := by
  induction k generalizing p d with
  | zero =>
    cases p with
    | nil => simp [block,paths,nil_append,schedule,tail,
        show allOrders d f = 0 by simpa using h]
    | cons a p =>
      simp only [paths,schedule,length_cons,range'_succ,tail,wait,mul_one]
      exact boundAll d _ M fun l hl => small _ (hl.append_left _)
  | succ k ih =>
    cases p with
    | nil =>
      simp only [nil_append] at h
      simp [block,stopped d f h,schedule,tail]
    | cons a p =>
      have next (q e : List α) (perm : (q++e).Perm ((a::p)++d)) :=
        ih q e (by rw [← len,← length_append,← length_append]; exact perm.length_eq)
          (by unfold allOrders S at h ⊢; rw [(perm.permutations'.map f).sum_eq]; exact h)
          (fun l hl => small l (hl.trans perm))
      have fail (q : List α) (hq : q.Perm (a::p)) :
          block q d (paths f k) ≤ d.length.factorial * tail n (schedule (a::p) d) k * M := by
        simpa only [schedule,hq.length_eq] using next q d (hq.append_right d)
      have good := next p (a::d) perm_middle
      rw [paths]
      apply (pushBound a p d _ _ fail).trans
      apply (add_le_add le_rfl good).trans_eq
      simp only [schedule,length_cons,range'_succ,tail,wait,Nat.factorial_succ]
      simp only [length_cons] at len
      subst n
      push_cast
      ring

lemma subtractConst (l : List (List α)) (f g : List α → ℝ) (u : ℝ)
    (h : ∀ x ∈ l, g x = f x - u) : S l g = S l f - l.length * u := by
  induction l with
  | nil => simp [S]
  | cons a l ih =>
    change g a + S l g = f a + S l f - _
    rw [h a (by simp),ih (fun x hx => h x (by simp [hx])),length_cons]
    push_cast
    ring

lemma centered (d : List α) (f : List α → ℝ) (u : ℝ) (k : ℕ) :
    paths (fun x => f x - u) k d = paths f k d - (d.length:ℝ)^k * u := by
  induction k generalizing d with
  | zero => simp [paths]
  | succ k ih =>
    cases d with
    | nil => simp [paths,step]
    | cons a l =>
      simp only [paths,step,ins]
      rw [subtractConst _ (paths f k) _ ((↑(a::l).length:ℝ)^k*u)]
      · rw [length_permutations'Aux,length_cons,pow_succ]; ring
      intro x hx
      have mem : x ∈ (a::l).permutations' :=
        mem_flatMap.mpr ⟨l,mem_permutations'.mpr (Perm.refl _),hx⟩
      rw [ih,(mem_permutations'.mp mem).length_eq]

lemma orderCount [DecidableEq α] (d : List α) (hd : d.Nodup)
    (B : Finset (List α)) (ok : ∀ x ∈ B, x.Perm d) :
    allOrders d (fun x => if x ∈ B then 1 else 0) = B.card ∧ B.card ≤ d.length.factorial := by
  have nd := (permutations_perm_permutations' d).nodup_iff.mp (nodup_permutations d hd)
  have sub : B ⊆ d.permutations'.toFinset := fun x hx =>
    mem_toFinset.mpr (mem_permutations'.mpr (ok x hx))
  constructor
  · unfold allOrders S
    rw [← List.sum_toFinset _ nd,← Finset.sum_filter,
      show d.permutations'.toFinset.filter (· ∈ B) = B from by
        ext x; simp only [Finset.mem_filter,and_iff_right_of_imp (fun h => sub h)]]
    simp
  · have le := Finset.card_le_card sub
    rw [List.toFinset_card_of_nodup nd,← (permutations_perm_permutations' d).length_eq,
      length_permutations] at le
    exact le

lemma negativeSum (l : List (List α)) (g : List α → ℝ) : S l (-g) = -S l g := by
  induction l with
  | nil => simp [S]
  | cons a l ih =>
    change -g a + S l (-g) = -(g a + S l g)
    rw [ih,neg_add]

lemma negativePaths (g : List α → ℝ) (k : ℕ) (d : List α) :
    paths (-g) k d = -paths g k d := by
  induction k generalizing d with
  | zero => rfl
  | succ k ih =>
    cases d with
    | nil => simp [paths,step]
    | cons a l =>
      have e : paths (-g) k = -paths g k := funext ih
      rw [paths,paths,e,step,step,ins,ins,negativeSum]

-- z is the centered count, t the number of histories still live.
lemma mixture (z u t : ℝ) (low : 0 ≤ u) (high : u ≤ 1) (ht : 0 ≤ t)
    (lo : -z ≤ t*u) (hi : z ≤ t*(1-u)) : |z| ≤ t := by
  have mix : ∃ r ∈ Set.Icc (0:ℝ) 1, z = t*(r-u) := by
    rcases ht.eq_or_lt with h|h
    · subst t; exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith⟩
    refine ⟨(z+t*u)/t,⟨div_nonneg (by linarith) ht,(div_le_one h).mpr (by linarith)⟩,?_⟩
    rw [mul_sub,mul_div_cancel₀ _ h.ne']; ring
  obtain ⟨r,hr,e⟩ := mix
  rw [e,abs_mul,abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ ht |>.trans_eq (mul_one t)
  rw [abs_le]
  constructor <;> linarith [hr.1,hr.2]

/-- prob.chains.shuffle.proof. The numerator counts the successful slot histories.
The initial list names the distinct cards, in order from top to bottom. -/
theorem shuffle [DecidableEq α] (d : List α) (hd : d.Nodup) (len : d.length = n)
    (hn : 2 ≤ n) (c : ℝ) (_hc : 0 ≤ c) (hk : (n:ℝ)*Real.log n + c*n ≤ k)
    (B : Finset (List α)) (ok : ∀ x ∈ B, x.Perm d) :
    |paths (fun x => if x ∈ B then 1 else 0) k d / (n:ℝ)^k -
      (B.card:ℝ)/n.factorial| ≤ Real.exp (-c) := by
  let f := fun x => if x ∈ B then (1:ℝ) else 0
  let u := (B.card:ℝ)/n.factorial
  obtain ⟨cnt,le⟩ := orderCount d hd B ok
  rw [len] at le
  have hu : u ≤ 1 := (div_le_one (by positivity : 0 < (n.factorial:ℝ))).mpr
    (by exact_mod_cast le)
  have low : 0 ≤ u := by unfold u; positivity
  have zero : allOrders d (fun x => f x-u) = 0 := by
    change S d.permutations' _ = _
    rw [subtractConst _ f _ u (fun _ _ => rfl),
      ← (permutations_perm_permutations' d).length_eq,length_permutations,len]
    change allOrders d f - _ = _
    rw [show allOrders d f = B.card from cnt,mul_div_cancel₀ _ (by positivity : (n.factorial:ℝ) ≠ 0),
      sub_self]
  have rev : (stages n).Perm (schedule d ([] : List α)) := by
    simp [stages,schedule,len,range'_eq_map_range,Nat.one_add]
  have estimate (g : List α → ℝ) (M : ℝ) (h : allOrders d g = 0)
      (sm : ∀ x, g x ≤ M) : paths g k d ≤ tail n (stages n) k * M := by
    have e := live d [] n (by simp [len]) g (by simpa using h) M (fun x _ => sm x) k
    simpa only [block,allOrders,permutations',S,map_cons,map_nil,sum_cons,sum_nil,add_zero,
      append_nil,length_nil,Nat.factorial_zero,Nat.cast_one,one_mul,← reorder n rev] using e
  let g := fun x => f x - u
  have hi := estimate g (1-u) zero (by intro x; simp [g,f]; split <;> norm_num)
  have neg : allOrders d (-g) = 0 := by
    change allOrders d g = 0 at zero
    unfold allOrders
    rw [negativeSum,show S d.permutations' g = 0 from zero,neg_zero]
  have lo := estimate (-g) u neg (by intro x; simp [g,f]; split <;> norm_num)
  rw [negativePaths] at lo
  have err := mixture (paths g k d) u (tail n (stages n) k) low hu (coupon n le_rfl k).1 lo hi
  unfold g at err
  rw [centered,len] at err
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have one : ((n:ℝ)-1)/n ≤ Real.exp (-1/(n:ℝ)) := by
    convert Real.add_one_le_exp (-1/(n:ℝ)) using 1
    field_simp
    ring
  have ge : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  change |paths f k d / (n:ℝ)^k - u| ≤ _
  rw [div_sub' (by positivity),abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^k)]
  calc
    _ ≤ (n:ℝ)*((n:ℝ)-1)^k / (n:ℝ)^k :=
      div_le_div_of_nonneg_right (err.trans (coupon n le_rfl k).2) (by positivity)
    _ = n * (((n:ℝ)-1)/n)^k := by rw [div_pow,mul_div_assoc]
    _ ≤ n * Real.exp (-1/(n:ℝ))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by linarith) pos.le) one k) pos.le
    _ = n * Real.exp (-(k:ℝ)/n) := by rw [← Real.exp_natCast_mul]; congr 2; ring
    _ ≤ n * Real.exp (-Real.log n - c) := by
      apply mul_le_mul_of_nonneg_left _ pos.le
      rw [Real.exp_le_exp,div_le_iff₀ pos]
      linarith
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log pos,← mul_assoc,
        mul_inv_cancel₀ pos.ne',one_mul]

end
end Arche.Lessons.MarkovChains.Shuffle
