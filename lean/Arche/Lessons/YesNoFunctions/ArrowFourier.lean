import Arche.Lessons.Voting.ArrowPivotal
import Arche.Lessons.YesNoFunctions.Expansion

/-! Arrow's theorem by a mean over random preferences. Of the file on the pivotal voter only the
definitions (preferences, rules, unanimity, independence, moving a set to the top) are used. -/
namespace Arche.Lessons.YesNoFunctions.ArrowFourier
open Finset hiding inf
open Shared Expansion
open Voting.ArrowPivotal (Pref Profile Rule Pareto IIA Controls Three liftSet standard third)
open scoped Classical

variable {N X : Type} [Fintype N] [Fintype X]

/-! ### Votes and orders -/

/-- The vote on `(x,y)`: the sign `1` for the voters who prefer `x` to `y`. -/
noncomputable def vote (P : Profile N X) (x y : X) : Cube N := fun i => if (P i).r x y then 1 else -1

omit [Fintype N] [Fintype X] in
lemma vote_eq_one (P : Profile N X) (x y : X) (i : N) : vote P x y i = 1 ↔ (P i).r x y := by
  unfold vote; split_ifs with h <;> simp [h]

omit [Fintype N] [Fintype X] in
/-- The vote on `(y,x)` is `-v`. -/
lemma vote_swap (P : Profile N X) {x y : X} (h : x ≠ y) : vote P y x = -vote P x y := by
  funext i
  have := (P i).asym (a := x) (b := y)
  have := (P i).total h
  unfold vote
  by_cases a : (P i).r x y <;> by_cases b : (P i).r y x <;> simp_all

/-- The order `x > y > z`, with all further alternatives after these three. -/
noncomputable def order (x y z : X) : Pref X := liftSet (liftSet (liftSet standard {z}) {y}) {x}

omit [Fintype N] in
/-- The profile in which the voters with `v_i = 1` have the order `p`, and the others `q`. -/
noncomputable def split (v : Cube N) (p q : Pref X) : Profile N X := fun i => if v i = 1 then p else q

omit [Fintype N] [Fintype X] in
lemma vote_split {v : Cube N} {p q : Pref X} {x y : X} (hp : p.r x y) (hq : ¬q.r x y) :
    vote (split v p q) x y = v := by
  funext i
  unfold vote split
  rcases Int.units_eq_one_or (v i) with h | h
  · simp [h, hp]
  · have : ¬(-1 : ℤˣ) = 1 := by decide
    simp [h, hq, this]

/-! ### Step 1: one function for all pairs -/

section One
variable (F : Rule N X)

/-- `f_{xy}(v) = 1`: the alternative `x` beats `y` in each profile with the vote `v` on `(x,y)`. -/
def Wins (x y : X) (v : Cube N) : Prop := ∀ P : Profile N X, vote P x y = v → (F P).r x y

variable {F} (un : Pareto F) (ind : IIA F)

omit [Fintype N] [Fintype X] in
include ind in
/-- By independence one profile with the vote `v` decides. -/
lemma wins_iff (P : Profile N X) (x y : X) : Wins F x y (vote P x y) ↔ (F P).r x y := by
  refine ⟨fun h => h P rfl, fun h Q e => (ind P Q x y fun i => ?_).mp h⟩
  rw [← vote_eq_one, ← vote_eq_one, e]

include un ind

omit [Fintype N] in
/-- `f_{xy} ≤ f_{xz}`. -/
lemma right {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) {v : Cube N} (h : Wins F x y v) :
    Wins F x z v := by
  let P := split v (order x y z) (order y z x)
  have a : (F P).r x y := h P (vote_split
    (by simp [order, liftSet, xy, xy.symm]) (by simp [order, liftSet, xy, yz, xy.symm]))
  have b : (F P).r y z := un P y z fun i => by
    by_cases c : v i = 1 <;> simp [P, split, c, order, liftSet, yz, xy.symm, yz.symm, xz.symm]
  have e : vote P x z = v := vote_split
    (by simp [order, liftSet, xz.symm]) (by simp [order, liftSet, xy, xz, xz.symm, yz.symm])
  rw [← e]
  exact (wins_iff ind P x z).mpr ((F P).chain a b)

omit [Fintype N] in
/-- `f_{xy} ≤ f_{zy}`. -/
lemma left {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) {v : Cube N} (h : Wins F x y v) :
    Wins F z y v := by
  let P := split v (order z x y) (order y z x)
  have a : (F P).r x y := h P (vote_split
    (by simp [order, liftSet, xy, xz, yz, xy.symm]) (by simp [order, liftSet, xy, xy.symm]))
  have b : (F P).r z x := un P z x fun i => by
    by_cases c : v i = 1 <;> simp [P, split, c, order, liftSet, xy, xz, yz.symm, xz.symm]
  have e : vote P z y = v := vote_split
    (by simp [order, liftSet, yz]) (by simp [order, liftSet, yz.symm])
  rw [← e]
  exact (wins_iff ind P z y).mpr ((F P).chain b a)

omit [Fintype N] in
/-- The six functions of three alternatives: each is at most each other one. -/
lemma three {x y z : X} (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z) {v : Cube N} (h : Wins F x y v) :
    Wins F x z v ∧ Wins F y z v ∧ Wins F y x v ∧ Wins F z x v ∧ Wins F z y v := by
  have h₁ := right un ind xy yz xz h
  have h₂ := left un ind xz yz.symm xy h₁
  have h₃ := right un ind yz xz.symm xy.symm h₂
  have h₄ := left un ind xy.symm xz yz h₃
  have h₅ := right un ind xz.symm xy yz.symm h₄
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

omit [Fintype N] in
/-- All functions `f_{xy}` are equal. -/
lemma common (t : Three X) {x y u w : X} (xy : x ≠ y) (uw : u ≠ w) {v : Cube N}
    (h : Wins F x y v) : Wins F u w v := by
  have toRight {w : X} (xw : x ≠ w) : Wins F x w v := by
    by_cases e : y = w
    · exact e ▸ h
    · exact (three un ind xy e xw h).1
  have toLeft {x' u' w' : X} (a : x' ≠ w') (b : u' ≠ w') (k : Wins F x' w' v) : Wins F u' w' v := by
    by_cases e : x' = u'
    · exact e ▸ k
    · exact (three un ind a b.symm e k).2.2.2.2
  by_cases wx : w = x
  · subst wx
    obtain ⟨z, zx, zy⟩ := third t w y
    exact toLeft xy.symm uw (three un ind xy zy.symm zx.symm h).2.2.1
  · exact toLeft (Ne.symm wx) uw (toRight (Ne.symm wx))

omit [Fintype N] in
/-- Step 1. -/
lemma step1 (t : Three X) : ∃ f : Cube N → ℝ, YesNo f ∧
    (∀ x y, x ≠ y → ∀ P : Profile N X, (F P).r x y ↔ f (vote P x y) = 1) ∧
    (∀ v, f (-v) = -f v) ∧ f 1 = 1 := by
  obtain ⟨a, b, c, ab, bc, ac⟩ := id t
  let f : Cube N → ℝ := fun v => if Wins F a b v then 1 else -1
  have one (v) : f v = 1 ↔ Wins F a b v := by
    simp only [f]; split_ifs with h <;> simp [h]; norm_num
  have yes : YesNo f := fun v => by simp only [f]; split_ifs <;> simp
  have rule (x y) (xy : x ≠ y) (P : Profile N X) : (F P).r x y ↔ f (vote P x y) = 1 := by
    rw [one, ← wins_iff ind P x y]
    exact ⟨common un ind t xy ab, common un ind t ab xy⟩
  have get (v : Cube N) : ∃ P : Profile N X, vote P a b = v :=
    ⟨split v (order a b c) (order b a c), vote_split
      (by simp [order, liftSet, ab.symm]) (by simp [order, liftSet, ab, ab.symm])⟩
  refine ⟨f, yes, rule, fun v => ?_, ?_⟩
  · obtain ⟨P, rfl⟩ := get v
    have h₁ := rule a b ab P
    have h₂ := rule b a ab.symm P
    rw [vote_swap P ab] at h₂
    have asym := (F P).asym (a := a) (b := b)
    have total := (F P).total ab
    rw [h₁, h₂] at asym total
    rcases yes (vote P a b) with p | p <;> rcases yes (-vote P a b) with q | q <;>
      rw [p, q] at asym total ⊢ <;>
      first | (norm_num; done) | (exfalso; revert asym total; norm_num)
  · obtain ⟨P, hP⟩ := get 1
    rw [← hP]
    refine (rule a b ab P).mp (un P a b fun i => ?_)
    rw [← vote_eq_one, hP]; rfl

end One

/-! ### Step 2: the mean over random preferences -/

/-- The six orders of `a,b,c`: `abc, acb, bac, bca, cab, cba`. -/
noncomputable def six (a b c : X) : Fin 6 → Pref X :=
  ![order a b c, order a c b, order b a c, order b c a, order c a b, order c b a]

/-- The signs on `(a,b)`. -/
def p : Fin 6 → ℤˣ := ![1, 1, -1, -1, 1, -1]
/-- The signs on `(b,c)`. -/
def q : Fin 6 → ℤˣ := ![1, -1, 1, 1, -1, -1]
/-- The signs on `(c,a)`. -/
def r : Fin 6 → ℤˣ := ![-1, -1, -1, 1, 1, 1]

/-- The six triples of signs are exactly those that are not constant, each once. -/
lemma triples : Function.Injective (fun o => (p o, q o, r o)) ∧
    ∀ u v w : ℤˣ, (∃ o, (p o, q o, r o) = (u, v, w)) ↔ ¬(u = v ∧ v = w) := by decide

omit [Fintype N] in
/-- The votes of the profile with the orders `ω`. -/
lemma votes {a b c : X} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) (ω : N → Fin 6) :
    vote (fun i => six a b c (ω i)) a b = (fun i => p (ω i)) ∧
    vote (fun i => six a b c (ω i)) b c = (fun i => q (ω i)) ∧
    vote (fun i => six a b c (ω i)) c a = fun i => r (ω i) := by
  have table (o : Fin 6) : ((if (six a b c o).r a b then 1 else -1 : ℤˣ) = p o) ∧
      ((if (six a b c o).r b c then 1 else -1 : ℤˣ) = q o) ∧
      ((if (six a b c o).r c a then 1 else -1 : ℤˣ) = r o) := by
    fin_cases o <;>
      simp [six, p, q, r, order, liftSet, ab, bc, ac, ab.symm, bc.symm, ac.symm]
  exact ⟨funext fun i => (table (ω i)).1, funext fun i => (table (ω i)).2.1,
    funext fun i => (table (ω i)).2.2⟩

/-- The mean if each voter chooses one of the six orders with probability `1/6`, independently. -/
noncomputable def avg (G : (N → Fin 6) → ℝ) : ℝ := (∑ ω, G ω) / 6 ^ Fintype.card N

lemma avg_sum {κ : Type*} (s : Finset κ) (G : κ → (N → Fin 6) → ℝ) :
    avg (fun ω => ∑ k ∈ s, G k ω) = ∑ k ∈ s, avg (G k) := by
  simp only [avg, sum_div]; exact sum_comm

lemma avg_mul (c : ℝ) (G : (N → Fin 6) → ℝ) : avg (fun ω => c * G ω) = c * avg G := by
  simp only [avg, ← mul_sum, mul_div_assoc]

lemma avg_add (G H : (N → Fin 6) → ℝ) : avg (fun ω => G ω + H ω) = avg G + avg H := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_const (c : ℝ) : avg (fun _ : N → Fin 6 => c) = c := by
  simp [avg]

/-- The voters are independent: the mean of a product is the product of the means. -/
lemma avg_prod (h : N → Fin 6 → ℝ) : avg (fun ω => ∏ i, h i (ω i)) = ∏ i, (∑ o, h i o) / 6 := by
  rw [avg, prod_div_distrib, prod_univ_sum, Fintype.piFinset_univ]; simp

/-- What is used of two of the three signs: means `0`, `0` and `-1/3`. -/
def Related (s t : Fin 6 → ℤˣ) : Prop :=
  (∑ o, sgn (s o)) / 6 = 0 ∧ (∑ o, sgn (t o)) / 6 = 0 ∧ (∑ o, sgn (s o) * sgn (t o)) / 6 = -(1 / 3)

lemma related_pq : Related p q := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_succ, p, q, sgn]
lemma related_qr : Related q r := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_succ, q, r, sgn]
lemma related_rp : Related r p := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_succ, r, p, sgn]

/-- `E(χ_S(p) χ_T(q))` is `(-1/3)^{|S|}` if `S = T`, and `0` otherwise. -/
lemma avg_chi {s t : Fin 6 → ℤˣ} (h : Related s t) (S T : Finset N) :
    avg (fun ω => chi S (fun i => s (ω i)) * chi T fun i => t (ω i))
      = if S = T then (-(1 / 3) : ℝ) ^ #S else 0 := by
  have as_prod (ω : N → Fin 6) : chi S (fun i => s (ω i)) * chi T (fun i => t (ω i))
      = ∏ i, (if i ∈ S then sgn (s (ω i)) else 1) * if i ∈ T then sgn (t (ω i)) else 1 := by
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter]; rfl
  simp only [as_prod]
  rw [avg_prod fun i o => (if i ∈ S then sgn (s o) else 1) * if i ∈ T then sgn (t o) else 1]
  obtain ⟨h₁, h₂, h₃⟩ := h
  split_ifs with e
  · subst e
    have e : (-(1 / 3) : ℝ) ^ #S = ∏ i, if i ∈ S then -(1 / 3) else 1 := by
      rw [prod_ite_mem, univ_inter, prod_const]
    rw [e]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simpa [hi] using h₃
    · simp [hi]
  · obtain ⟨i, hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! c; exact e (Finset.ext c)
    refine prod_eq_zero (mem_univ i) ?_
    by_cases a : i ∈ S <;> by_cases b : i ∈ T
    · exact absurd ⟨fun _ => b, fun _ => a⟩ hi
    · simpa [a, b] using h₁
    · simpa [a, b] using h₂
    · exact absurd ⟨fun c => absurd c a, fun c => absurd c b⟩ hi

/-- `E(f(p) f(q)) = ∑ (-1/3)^{|S|} f̂(S)²`. -/
lemma correlation (f : Cube N → ℝ) {s t : Fin 6 → ℤˣ} (h : Related s t) :
    avg (fun ω => f (fun i => s (ω i)) * f fun i => t (ω i))
      = ∑ S : Finset N, (-(1 / 3) : ℝ) ^ #S * coeff f S ^ 2 := by
  have expand (ω : N → Fin 6) : f (fun i => s (ω i)) * f (fun i => t (ω i))
      = ∑ S, ∑ T, coeff f S * coeff f T
          * (chi S (fun i => s (ω i)) * chi T fun i => t (ω i)) := by
    conv_lhs => rw [expansion f, expansion f (fun i => t (ω i)), sum_mul_sum]
    exact sum_congr rfl fun S _ => sum_congr rfl fun T _ => by ring
  simp only [expand, avg_sum, avg_mul, avg_chi h]
  refine sum_congr rfl fun S _ => ?_
  simp; ring

/-- Step 2. -/
lemma step2 {F : Rule N X} (t : Three X) {f : Cube N → ℝ} (hf : YesNo f)
    (rule : ∀ x y, x ≠ y → ∀ P : Profile N X, (F P).r x y ↔ f (vote P x y) = 1) :
    ∑ S : Finset N, (-(1 / 3) : ℝ) ^ #S * coeff f S ^ 2 = -(1 / 3) := by
  obtain ⟨a, b, c, ab, bc, ac⟩ := t
  -- the common preference is a total order, so the three results are not constant
  have point (ω : N → Fin 6) :
      f (fun i => p (ω i)) * f (fun i => q (ω i)) + f (fun i => q (ω i)) * f (fun i => r (ω i))
        + f (fun i => r (ω i)) * f (fun i => p (ω i)) = -1 := by
    obtain ⟨vp, vq, vr⟩ := votes ab bc ac ω
    have h₁ := rule a b ab fun i => six a b c (ω i)
    have h₂ := rule b c bc fun i => six a b c (ω i)
    have h₃ := rule c a ac.symm fun i => six a b c (ω i)
    rw [vp] at h₁; rw [vq] at h₂; rw [vr] at h₃
    set R := F fun i => six a b c (ω i)
    have notAll : ¬(R.r a b ∧ R.r b c ∧ R.r c a) := fun ⟨u, v, w⟩ => R.asym (R.chain u v) w
    have notNone : R.r a b ∨ R.r b c ∨ R.r c a := by
      by_contra! n
      exact R.asym (R.chain ((R.total bc).resolve_left n.2.1) ((R.total ab).resolve_left n.1))
        ((R.total ac.symm).resolve_left n.2.2)
    rw [h₁, h₂, h₃] at notAll notNone
    rcases hf fun i => p (ω i) with u | u <;> rcases hf fun i => q (ω i) with v | v <;>
      rcases hf fun i => r (ω i) with w | w <;> rw [u, v, w] at notAll notNone ⊢ <;>
      first | (norm_num; done) | (exfalso; revert notAll notNone; norm_num)
  have total : avg (fun ω : N → Fin 6 =>
      f (fun i => p (ω i)) * f (fun i => q (ω i)) + f (fun i => q (ω i)) * f (fun i => r (ω i))
        + f (fun i => r (ω i)) * f (fun i => p (ω i))) = -1 := by
    simp only [point, avg_const]
  rw [avg_add, avg_add, correlation f related_pq, correlation f related_qr,
    correlation f related_rp] at total
  linarith

/-! ### Step 3: only single coordinates -/

lemma step3 {f : Cube N → ℝ} (hf : YesNo f) (odd : ∀ v, f (-v) = -f v) (f1 : f 1 = 1)
    (eq : ∑ S : Finset N, (-(1 / 3) : ℝ) ^ #S * coeff f S ^ 2 = -(1 / 3)) :
    ∃ d, ∀ v, f v = sgn (v d) := by
  have squares : ∑ S, coeff f S ^ 2 = 1 := by rw [← mean_sq, hf.mean_sq]
  have empty : coeff f ∅ = 0 := by
    have h := mean_equiv (Equiv.neg (Cube N)) f
    simp only [Equiv.neg_apply, odd, mean_neg] at h
    rw [coeff_empty]; linarith
  have power {k : ℕ} (hk : 2 ≤ k) : (0 : ℝ) < (-(1 / 3)) ^ k + 1 / 3 := by
    have a : |(-(1 / 3) : ℝ) ^ k| ≤ (1 / 3) ^ 2 := by
      rw [abs_pow, abs_neg, abs_of_pos (by norm_num)]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have := (abs_le.mp a).1
    norm_num at this ⊢; linarith
  have zero : ∑ S : Finset N, ((-(1 / 3) : ℝ) ^ #S + 1 / 3) * coeff f S ^ 2 = 0 := by
    simp only [add_mul, sum_add_distrib, ← mul_sum, eq, squares]; norm_num
  have terms (S : Finset N) : 0 ≤ ((-(1 / 3) : ℝ) ^ #S + 1 / 3) * coeff f S ^ 2 := by
    rcases Nat.lt_or_ge #S 2 with h | h
    · rcases (by omega : #S = 0 ∨ #S = 1) with k | k
      · rw [card_eq_zero.mp k, empty]; simp
      · simp [k]
    · exact mul_nonneg (power h).le (sq_nonneg _)
  have large (S : Finset N) (h : 2 ≤ #S) : coeff f S = 0 := by
    have := (sum_eq_zero_iff_of_nonneg fun S _ => terms S).mp zero S (mem_univ S)
    exact pow_eq_zero_iff two_ne_zero |>.mp ((mul_eq_zero.mp this).resolve_left (power h).ne')
  -- so `f` is a sum over single coordinates
  let a : N → ℝ := fun i => coeff f {i}
  have single (G : Finset N → ℝ) (hG : ∀ S, coeff f S = 0 → G S = 0) :
      ∑ S, G S = ∑ i, G {i} := by
    rw [← sum_subset (subset_univ (univ.map ⟨fun i : N => {i}, singleton_injective⟩))]
    · simp
    · intro S _ hS
      refine hG S ?_
      rcases Nat.lt_or_ge #S 2 with h | h
      · rcases (by omega : #S = 0 ∨ #S = 1) with k | k
        · rw [card_eq_zero.mp k, empty]
        · obtain ⟨i, rfl⟩ := card_eq_one.mp k
          exact absurd (by simp) hS
      · exact large S h
  have form (v) : f v = ∑ i, a i * sgn (v i) := by
    rw [expansion f v, single (fun S => coeff f S * chi S v) fun S h => by simp [h]]
    simp [a, chi]
  have norm : ∑ i, a i ^ 2 = 1 := by
    rw [← squares, single (fun S => coeff f S ^ 2) fun S h => by simp [h]]
  -- a change of `v_i` changes the value by `±2a_i`
  have jump (v : Cube N) (i) : f v - f (Shared.flip i v) = 2 * a i * sgn (v i) := by
    rw [form, form, ← sum_sub_distrib, sum_eq_single i]
    · rw [flip_self, sgn_neg]; ring
    · intro j _ h; rw [flip_ne h]; ring
    · simp
  have values (i) : a i = -1 ∨ a i = 0 ∨ a i = 1 := by
    have j := jump 1 i
    simp only [Pi.one_apply, sgn_one, mul_one] at j
    rcases hf 1 with u | u <;> rcases hf (Shared.flip i 1) with w | w <;> rw [u, w] at j
    · right; left; linarith
    · right; right; linarith
    · left; linarith
    · right; left; linarith
  obtain ⟨d, hd⟩ : ∃ d, a d ≠ 0 := by
    by_contra! c; simp [c] at norm
  have sq : a d ^ 2 = 1 := by
    rcases values d with h | h | h
    · rw [h]; norm_num
    · exact absurd h hd
    · rw [h]; norm_num
  have others (j) (h : j ≠ d) : a j = 0 := by
    rw [← add_sum_erase _ _ (mem_univ d), sq] at norm
    have z : ∑ x ∈ univ.erase d, a x ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp
      ((sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (a x)).mp z j (by simp [h]))
  have only (v) : f v = a d * sgn (v d) := by
    rw [form, sum_eq_single d (fun j _ h => by rw [others j h, zero_mul]) (by simp)]
  have ad : a d = 1 := by have := only 1; simpa [f1] using this.symm
  exact ⟨d, fun v => by rw [only, ad, one_mul]⟩

/-! ### Step 4: the dictator -/

/-- comb.choices.arrow.proof-by-fourier-analysis -/
theorem arrow (F : Rule N X) (un : Pareto F) (ind : IIA F) (t : Three X) :
    ∃ d : N, ∀ x y, Controls F d x y := by
  obtain ⟨f, yes, rule, odd, f1⟩ := step1 un ind t
  obtain ⟨d, hd⟩ := step3 yes odd f1 (step2 t yes rule)
  refine ⟨d, fun x y P h => ?_⟩
  rw [rule x y ((P d).ne h) P, hd, (vote_eq_one P x y d).mpr h, sgn_one]

/-! ### Remarks -/

/-- The probability that the three results `f(p)`, `f(q)`, `f(r)` form no cycle. -/
theorem noCycle {f : Cube N → ℝ} (hf : YesNo f) :
    avg (fun ω : N → Fin 6 => if f (fun i => p (ω i)) = f (fun i => q (ω i)) ∧
        f (fun i => q (ω i)) = f (fun i => r (ω i)) then 0 else 1)
      = 3 / 4 - 3 / 4 * ∑ S : Finset N, (-(1 / 3) : ℝ) ^ #S * coeff f S ^ 2 := by
  have h (ω : N → Fin 6) : (if f (fun i => p (ω i)) = f (fun i => q (ω i)) ∧
        f (fun i => q (ω i)) = f (fun i => r (ω i)) then (0 : ℝ) else 1)
      = 3 / 4 + -(1 / 4) * (f (fun i => p (ω i)) * f (fun i => q (ω i))
        + f (fun i => q (ω i)) * f (fun i => r (ω i))
        + f (fun i => r (ω i)) * f (fun i => p (ω i))) := by
    rcases hf fun i => p (ω i) with u | u <;> rcases hf fun i => q (ω i) with v | v <;>
      rcases hf fun i => r (ω i) with w | w <;> rw [u, v, w] <;> norm_num
  simp only [h]
  rw [avg_add, avg_const, avg_mul, avg_add, avg_add, correlation f related_pq,
    correlation f related_qr, correlation f related_rp]
  ring

end Arche.Lessons.YesNoFunctions.ArrowFourier
