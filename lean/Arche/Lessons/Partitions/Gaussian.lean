import Mathlib
import Arche.Lessons.Partitions.Basic

namespace Arche.Lessons.Partitions.Gaussian
open Finset
noncomputable section

-- Read the word from right to left. The rows are padded and shortest first.
def words : ℕ → ℕ → Finset (List Bool)
  | 0, 0 => {[]}
  | k+1, 0 => (words k 0).image (true :: ·)
  | 0, w+1 => (words 0 w).image (false :: ·)
  | k+1, w+1 => (words k (w+1)).image (true :: ·) ∪
      (words (k+1) w).image (false :: ·)

def rows : List Bool → List ℕ
  | [] => []
  | true :: l => 0 :: rows l
  | false :: l => (rows l).map Nat.succ

def box (k w : ℕ) := (words k w).image rows

lemma mem_words (l : List Bool) (k w : ℕ) :
    l ∈ words k w ↔ l.count true = k ∧ l.count false = w := by
  induction l generalizing k w with
  | nil => cases k <;> cases w <;> simp [words]
  | cons b l ih =>
    cases b <;> cases k <;> cases w <;> simp [words, ih, and_comm]

lemma length_rows (l : List Bool) : (rows l).length = l.count true := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [rows, ih]

lemma sum_shift (l : List ℕ) : (l.map Nat.succ).sum = l.sum + l.length := by
  induction l <;> simp_all [Nat.succ_eq_add_one]; omega

lemma nozero (l : List ℕ) : 0 ∉ l.map Nat.succ := by simp

lemma unique_rows (a b : List Bool) (h : a.count false = b.count false)
    (e : rows a = rows b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c b => cases c <;> simp [rows] at h e
  | cons c a ih =>
    cases b with
    | nil => cases c <;> simp [rows] at h e
    | cons d b =>
      cases c <;> cases d <;> simp [rows] at e h ⊢
      · exact ih b h (List.map_injective_iff.mpr Nat.succ_injective e)
      · exact (nozero (rows a) (by rw [e]; simp)).elim
      · exact (nozero (rows b) (by rw [← e]; simp)).elim
      · exact ih b h e

lemma rectangle (l : List ℕ) (k w : ℕ) :
    l ∈ box k w ↔ l.length = k ∧ l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, x ≤ w := by
  simp only [box, mem_image, mem_words]
  constructor
  · rintro ⟨a, ⟨rfl,rfl⟩, rfl⟩
    refine ⟨length_rows _, ?_⟩
    induction a with
    | nil => simp [rows]
    | cons b a ih =>
      cases b <;> simp [rows, List.pairwise_map, ih.1] <;> exact ih.2
  · rintro ⟨rfl,h,u⟩
    induction w generalizing l with
    | zero =>
      induction l with
      | nil => exact ⟨[], by simp [rows]⟩
      | cons x l ih =>
        obtain ⟨a,ha,rfl⟩ := ih h.of_cons (fun y hy => u y (by simp [hy]))
        have hx := u x (by simp)
        exact ⟨true :: a, by simp [rows, ha, Nat.eq_zero_of_le_zero hx]⟩
    | succ w ih =>
      induction l with
      | nil =>
        obtain ⟨a,ha,ea⟩ := ih [] (by simp) (by simp)
        exact ⟨false :: a, by simp [rows, ha, ea]⟩
      | cons x l il =>
        cases x with
        | zero =>
          obtain ⟨a,ha,rfl⟩ := il h.of_cons (fun y hy => u y (by simp [hy]))
          exact ⟨true :: a, by simp [rows, ha]⟩
        | succ x =>
          let v := (x+1) :: l
          have pos : ∀ y ∈ v, 0 < y := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | hy
            · omega
            · exact lt_of_lt_of_le (Nat.succ_pos _) ((List.pairwise_cons.mp h).1 y hy)
          obtain ⟨a,ha,ea⟩ := ih (v.map Nat.pred)
            (List.pairwise_map.mpr (h.imp (fun hab => Nat.pred_le_pred hab)))
            (by
              intro y hy
              obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
              exact Nat.pred_le_pred (u z hz))
          refine ⟨false :: a, by simp [ha,v], ?_⟩
          rw [rows, ea, List.map_map]
          exact List.map_congr_left (fun y hy => Nat.succ_pred_eq_of_pos (pos y hy)) |>.trans
            (List.map_id _)

variable {R : Type} [CommRing R]
def G (q : R) (k w : ℕ) := ∑ l ∈ box k w, q ^ l.sum

lemma word_sum (q : R) (k w : ℕ) :
    G q k w = ∑ a ∈ words k w, q ^ (rows a).sum := by
  apply sum_image
  intro a ha b hb
  exact unique_rows _ _ (((mem_words ..).mp ha).2.trans ((mem_words ..).mp hb).2.symm)

lemma split_sum (f : List Bool → R) (k w : ℕ) :
    ∑ a ∈ words (k+1) (w+1), f a =
    (∑ a ∈ words k (w+1), f (true :: a)) +
    ∑ a ∈ words (k+1) w, f (false :: a) := by
  rw [words, sum_union (by simp [disjoint_left]), sum_image, sum_image]
  all_goals intro a ha b hb e; simpa using e

/-- comb.partitions.gaussian.proof, step 1. -/
theorem column (q : R) (k w : ℕ) :
    G q (k+1) (w+1) = G q k (w+1) + q^(k+1) * G q (k+1) w := by
  simp only [word_sum, split_sum, rows, List.sum_cons, zero_add, sum_shift, length_rows]
  rw [mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  rw [((mem_words ..).mp ha).1, pow_add, mul_comm]

def fac (q : R) (n : ℕ) := ∏ i ∈ range n, ∑ j ∈ range (i+1), q^j

@[simp] lemma edges (q : R) (n : ℕ) : G q 0 n = 1 ∧ G q n 0 = 1 := by
  induction n with
  | zero => simp [G, box, words, rows]
  | succ n ih =>
    rw [word_sum, word_sum] at ih
    rw [word_sum, word_sum, words, words, sum_image, sum_image]
    · simp only [rows, sum_shift, List.sum_cons, zero_add]
      refine ⟨Eq.trans (sum_congr rfl ?_) ih.1, ih.2⟩
      intro a ha
      simp [length_rows, ((mem_words ..).mp ha).1]
    all_goals intro a ha b hb e; simpa using e

/-- comb.partitions.gaussian.proof, step 2, with denominators cleared. -/
theorem factorial (q : R) (k w : ℕ) :
    G q k w * fac q k * fac q w = fac q (k+w) := by
  induction k generalizing w with
  | zero => simp [(edges q w).1, fac]
  | succ k ih =>
    induction w with
    | zero => simp [(edges q (k+1)).2, fac]
    | succ w hw =>
      have F (i : ℕ) : fac q (i+1) = fac q i * ∑ j ∈ range (i+1), q^j :=
        prod_range_succ _ _
      have h := ih (w+1)
      rw [show k+(w+1) = k+1+w by omega] at h
      rw [column, ← Nat.add_assoc, F (k+1+w), show k+1+w+1 = (k+1)+(w+1) by omega,
        sum_range_add, ← h]
      simp only [pow_add q (k+1), ← mul_sum]
      rw [← h] at hw
      rw [F k, F w] at hw ⊢
      linear_combination q^(k+1) * (∑ j ∈ range (w+1), q^j) * hw

def inversions : List Bool → ℕ
  | [] => 0
  | true :: a => inversions a
  | false :: a => inversions a + a.count true

lemma area (a : List Bool) : (rows a).sum = inversions a := by
  induction a with
  | nil => rfl
  | cons b a ih => cases b <;> simp [rows,inversions,sum_shift,length_rows,ih]

/-- comb.partitions.gaussian.proof, step 3. -/
theorem count_words (k w j : ℕ) :
    PowerSeries.coeff j (G (PowerSeries.X : PowerSeries ℤ) k w) =
    ((words k w).filter fun a => inversions a = j).card := by
  rw [word_sum, map_sum]
  simp [area, PowerSeries.coeff_X_pow, eq_comm]

-- The weight of the chosen positions, reading positions from zero.
def positions : List Bool → ℕ
  | [] => 0
  | _ :: a => positions a + a.count true

lemma staircase (a : List Bool) :
    positions a = (rows a).sum + a.count true * (a.count true - 1) / 2 := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    cases b <;> simp [positions, rows, sum_shift, length_rows, ih]
    · omega
    · have h (k : ℕ) : (k + 1) * k = k * (k - 1) + 2*k := by
        cases k <;> simp; ring
      have := h (a.count true)
      omega

def term (q t : R) (n k : ℕ) := q^(k*(k-1)/2) * G q k (n-k) * t^k


-- Occupation patterns, from the lowest level to the highest.
def states : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (states n).image (false :: ·) ∪ (states n).image (true :: ·)

lemma mem_states (l : List Bool) (n : ℕ) : l ∈ states n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [states]
  | succ n ih => cases l with
    | nil => simp [states]
    | cons b l => cases b <;> simp [states,ih]

lemma counts (l : List Bool) : l.count true + l.count false = l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp <;> omega

def state (f : ℕ → Bool → R) : List Bool → R
  | [] => 1
  | b :: l => f 0 b * state (fun i => f (i+1)) l

lemma choices (f : ℕ → Bool → R) (n : ℕ) :
    ∏ i ∈ range n, (f i false + f i true) = ∑ l ∈ states n, state f l := by
  induction n generalizing f with
  | zero => simp [states,state]
  | succ n ih =>
    rw [prod_range_succ', states, sum_union (by simp [disjoint_left]), sum_image, sum_image]
    · simp only [state, ← mul_sum, ← add_mul, ← ih]
      ring
    all_goals intro a ha b hb e; simpa using e


lemma byCount (f : ℕ → Bool → R) (n : ℕ) :
    ∏ i ∈ range n, (f i false + f i true) =
      ∑ k ∈ range (n+1), ∑ l ∈ words k (n-k), state f l := by
  have mem (l : List Bool) (hl : l ∈ states n) : l.count true ∈ range (n+1) := by
    have := counts l
    rw [mem_states] at hl
    rw [mem_range]; omega
  rw [choices, ← sum_fiberwise_of_maps_to (g := fun l => l.count true) mem]
  apply sum_congr rfl
  intro k hk
  have eq : (states n).filter (fun l => l.count true = k) = words k (n-k) := by
    ext l
    have := counts l
    rw [mem_range] at hk
    rw [mem_filter,mem_states,mem_words]
    omega
  rw [eq]

def selectTerm (q t : R) (i : ℕ) (b : Bool) := if b then q^i*t else 1

lemma selected (q t : R) (l : List Bool) :
    state (selectTerm q t) l = q^positions l * t^l.count true := by
  induction l generalizing t with
  | nil => simp [state,positions]
  | cons b l ih =>
    have e : (fun i => selectTerm q t (i+1)) = selectTerm q (q*t) := by
      funext i b
      simp [selectTerm,pow_succ,mul_assoc]
    rw [state,e,ih]
    cases b <;> simp [selectTerm,positions,mul_pow,pow_add] <;> ring

/-- comb.partitions.gaussian.proof, step 5. Group the choices of indices by
cardinality and subtract the staircase from the sum of their positions. -/
theorem expansion (q t : R) (n : ℕ) :
    ∏ i ∈ range n, (1 + q^i*t) = ∑ k ∈ range (n+1), term q t n k := by
  refine (byCount (selectTerm q t) n).trans ?_
  apply sum_congr rfl
  intro k _
  rw [term,word_sum,mul_sum,sum_mul]
  apply sum_congr rfl
  intro l hl
  rw [selected,staircase,((mem_words ..).mp hl).1,pow_add,mul_comm (q^(rows l).sum)]


-- The cited subspace count, by grouping independent tuples by their span.
section
variable (K V : Type) [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Finite V]
abbrev planes (k : ℕ) := {U : Submodule K V // Module.finrank K U = k}
abbrev frames (k : ℕ) := {f : Fin k → V // LinearIndependent K f}

lemma frame_count (k : ℕ) (hk : k ≤ Module.finrank K V) :
    Nat.card (planes K V k) * (∏ i ∈ range k, (Fintype.card K^k - Fintype.card K^i)) =
    ∏ i ∈ range k, (Fintype.card K^Module.finrank K V - Fintype.card K^i) := by
  classical
  let A := Σ U : planes K V k, frames K U.val k
  let f : A → frames K V k := fun ⟨U,s⟩ =>
    ⟨U.val.subtype ∘ s.val, s.property.map' _ (LinearMap.ker_eq_bot.mpr U.val.subtype_injective)⟩
  have E (U : planes K V k) (s : frames K U.val k) :
      Submodule.span K (Set.range (f ⟨U,s⟩).val) = U.val := by
    apply Submodule.eq_of_le_of_finrank_eq
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (s.val i).property
    rw [finrank_span_eq_card (f ⟨U,s⟩).property,U.property,Fintype.card_fin]
  have B : Function.Bijective f := by
    constructor
    · rintro ⟨U,s⟩ ⟨W,t⟩ h
      have e : U = W := Subtype.ext (by rw [← E U s, h, E W t])
      subst W
      have e : s = t := Subtype.ext (funext fun i => Subtype.ext (congrFun (congrArg Subtype.val h) i))
      rw [e]
    · rintro ⟨s,h⟩
      let U : planes K V k := ⟨Submodule.span K (Set.range s),
        by rw [finrank_span_eq_card h,Fintype.card_fin]⟩
      let t : Fin k → U.val := fun i => ⟨s i, Submodule.subset_span (Set.mem_range_self i)⟩
      exact ⟨⟨U,⟨t,LinearIndependent.of_comp U.val.subtype h⟩⟩,rfl⟩
  let _ := Fintype.ofFinite (planes K V k)
  have e := Nat.card_congr (Equiv.ofBijective f B)
  unfold A at e
  rw [Nat.card_sigma,card_linearIndependent hk,
    Fin.prod_univ_eq_prod_range (fun i => Fintype.card K^Module.finrank K V - Fintype.card K^i)] at e
  have C (U : planes K V k) : Nat.card (frames K U.val k) =
      ∏ i ∈ range k, (Fintype.card K^k - Fintype.card K^i) := by
    rw [card_linearIndependent (K := K) (V := U.val) (k := k) U.property.ge, U.property]
    exact Fin.prod_univ_eq_prod_range (fun i => Fintype.card K^k - Fintype.card K^i) k
  simpa only [C,sum_const,card_univ,smul_eq_mul,Nat.card_eq_fintype_card] using e

lemma plane_count (k : ℕ) (hk : k ≤ Module.finrank K V) :
    (Nat.card (planes K V k) : ℚ) =
    ∏ i ∈ range k, ((Fintype.card K : ℚ)^(Module.finrank K V-i)-1) /
      ((Fintype.card K : ℚ)^(i+1)-1) := by
  let q := Fintype.card K
  have hq : 1 < q := Fintype.one_lt_card
  have P (n : ℕ) (hn : k ≤ n) :
      ((∏ i ∈ range k, (q^n-q^i) : ℕ) : ℚ) =
      (∏ i ∈ range k, ((q:ℚ)^(n-i)-1)) * ∏ i ∈ range k, (q:ℚ)^i := by
    rw [Nat.cast_prod,← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have le : i ≤ n := le_trans (mem_range.mp hi).le hn
    rw [Nat.cast_sub (Nat.pow_le_pow_right (by omega) le),Nat.cast_pow,Nat.cast_pow,
      sub_mul,← pow_add,Nat.sub_add_cancel le,one_mul]
  have h := congrArg (Nat.cast : ℕ → ℚ) (frame_count K V k hk)
  rw [Nat.cast_mul,P k le_rfl,P _ hk,← mul_assoc] at h
  have hq' : 1 < (q:ℚ) := by exact_mod_cast hq
  have nz : (∏ i ∈ range k, (q:ℚ)^i) ≠ 0 := by positivity
  have e := mul_right_cancel₀ nz h
  rw [prod_div_distrib,← prod_range_reflect (fun i => (Fintype.card K:ℚ)^(i+1)-1) k]
  have D : (∏ i ∈ range k, ((q:ℚ)^(k-1-i+1)-1)) =
      ∏ i ∈ range k, ((q:ℚ)^(k-i)-1) :=
    prod_congr rfl fun i hi => by rw [show k-1-i+1 = k-i by have := mem_range.mp hi; omega]
  rw [D]
  apply (eq_div_iff _).mpr e
  exact prod_ne_zero_iff.mpr fun i hi => sub_ne_zero.mpr
    (one_lt_pow₀ hq' (by have := mem_range.mp hi; omega : k-i ≠ 0)).ne'
end
/-- comb.partitions.gaussian.proof, step 4, using the cited count. -/
theorem subspaces (K : Type) [Field K] [Fintype K] (k w : ℕ) :
    G (Fintype.card K : ℚ) k w =
      Nat.card {U : Submodule K (Fin (k+w) → K) // Module.finrank K U = k} := by
  have count := plane_count K (Fin (k+w) → K) k (by simp)
  rw [Module.finrank_pi,Fintype.card_fin] at count
  rw [count]
  let q : ℚ := Fintype.card K
  have hq : 1 < q := by unfold q; exact_mod_cast (Fintype.one_lt_card (α := K))
  have nz (i : ℕ) : 0 < ∑ j ∈ range (i+1), q^j :=
    sum_pos (fun j _ => pow_pos (by linarith) _) nonempty_range_add_one
  have fp (i : ℕ) : 0 < fac q i := prod_pos fun j _ => nz j
  have ratio (i : ℕ) (hi : i ∈ range k) :
      (q^(k+w-i)-1)/(q^(i+1)-1) =
      (∑ j ∈ range (k+w-i), q^j)/(∑ j ∈ range (i+1), q^j) := by
    rw [← geom_sum_mul, ← geom_sum_mul, mul_div_mul_right _ _ (by linarith : q-1 ≠ 0)]
  rw [prod_congr rfl ratio, prod_div_distrib]
  have rev : (∏ i ∈ range k, ∑ j ∈ range (k+w-i), q^j) =
      ∏ i ∈ range k, ∑ j ∈ range (w+i+1), q^j := by
    rw [← prod_range_reflect (fun i => ∑ j ∈ range (w+i+1), q^j) k]
    apply prod_congr rfl
    intro i hi
    rw [show k+w-i = w+(k-1-i)+1 by have := mem_range.mp hi; omega]
  rw [rev]
  apply (eq_div_iff (fp k).ne').mpr
  apply mul_right_cancel₀ (fp w).ne'
  rw [factorial, add_comm k w, mul_comm _ (fac q w)]
  exact prod_range_add (fun i => ∑ j ∈ range (i+1), q^j) w k

/-- comb.partitions.gaussian.proof, all four descriptions. Here w = n-k. -/
theorem gaussian (k w : ℕ) :
    (∀ q : R, G q k w * fac q k * fac q w = fac q (k+w)) ∧
    (∀ j, PowerSeries.coeff j (G (PowerSeries.X : PowerSeries ℤ) k w) =
        ((words k w).filter fun a => inversions a = j).card) ∧
    (∀ (K : Type) [Field K] [Fintype K], G (Fintype.card K : ℚ) k w =
      Nat.card {U : Submodule K (Fin (k+w) → K) // Module.finrank K U = k}) ∧
    (∀ q t : R, ∏ i ∈ range (k+w), (1 + q^i*t) =
      ∑ i ∈ range (k+w+1), term q t (k+w) i) :=
  ⟨fun q => factorial q k w, count_words k w, fun K _ _ => subspaces K k w,
    fun q t => expansion q t (k+w)⟩

end
end Arche.Lessons.Partitions.Gaussian
