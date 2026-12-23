import Mathlib
noncomputable section
open Polynomial MeasureTheory Filter Topology
namespace Arche.Lessons.Orthogonal.Recurrence

structure Data where
  μ : Measure ℝ
  moments : ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k) μ
  infinite : ∀ s : Finset ℝ, 0 < μ (↑s : Set ℝ)ᶜ
  p : Polynomial.Sequence ℝ
  monic : ∀ n, (p n).Monic
  orth : ∀ (n : ℕ) (q : ℝ[X]), q.degree < n → (∫ x, eval x (p n) * eval x q ∂μ) = 0

namespace Data
variable (d : Data)
def B (f g : ℝ[X]) := ∫ x, eval x f * eval x g ∂d.μ
def h (n : ℕ) := d.B (d.p n) (d.p n)
lemma int (f : ℝ[X]) : Integrable (fun x => eval x f) d.μ := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [eval_add]; exact hf.add hg
  | monomial n a => simpa [eval_monomial] using (d.moments n).const_mul a
lemma prod (f g : ℝ[X]) : Integrable (fun x => eval x f * eval x g) d.μ := by
  simpa using d.int (f*g)
lemma pos (n : ℕ) : 0 < d.h n := by
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => mul_self_nonneg _)
    (d.prod (d.p n) (d.p n))).2
  apply lt_of_lt_of_le (d.infinite (d.p n).roots.toFinset)
  apply measure_mono
  intro x
  simp [Function.mem_support, mem_roots (d.p.ne_zero n), IsRoot]
lemma sym (f g) : d.B f g = d.B g f := by simp [B, mul_comm]
lemma add (f g k) : d.B (f+g) k = d.B f k + d.B g k := by
  simp only [B, eval_add, add_mul, integral_add (d.prod f k) (d.prod g k)]
lemma sub (f g k) : d.B (f-g) k = d.B f k - d.B g k := by
  simp only [B, eval_sub, sub_mul, integral_sub (d.prod f k) (d.prod g k)]
lemma scale (a : ℝ) (f g) : d.B (a • f) g = a * d.B f g := by
  simp [B, smul_eq_C_mul, mul_assoc, integral_const_mul]
lemma diag (i j : ℕ) : d.B (d.p i) (d.p j) = if i=j then d.h i else 0 := by
  split_ifs with e
  · subst j; rfl
  rcases lt_or_gt_of_ne e with l|l
  · rw [sym]; exact d.orth _ _ (by simp [l])
  exact d.orth _ _ (by simp [l])
lemma basisInd {n : ℕ} {P : ℝ[X] → Prop} (f : ℝ[X]) (hf : f.degree ≤ n)
    (base : ∀ i ≤ n, P (d.p i)) (zero : P 0)
    (plus : ∀ f g, P f → P g → P (f+g))
    (mul : ∀ (a : ℝ) f, P f → P (a • f)) : P f := by
  have H := mem_degreeLE.mpr hf
  rw [← d.p.span_degreeLE (fun i _ => by rw [d.monic i]; exact isUnit_one)] at H
  clear hf
  induction H using Submodule.span_induction with
  | mem x hx => obtain ⟨i,hi,rfl⟩ := hx; exact base i hi
  | zero => exact zero
  | add x y _ _ hx hy => exact plus x y hx hy
  | smul a x _ hx => exact mul a x hx

lemma expand (n : ℕ) (f : ℝ[X]) (hf : f.degree ≤ n) :
    f = ∑ i ∈ Finset.range (n+1), (d.B f (d.p i) / d.h i) • d.p i := by
  refine d.basisInd (P := fun f => f = ∑ i ∈ Finset.range (n+1), (d.B f (d.p i) / d.h i) • d.p i) f hf ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega))]
    · simp [diag, (d.pos i).ne']
    intro j _ hj
    simp [diag, Ne.symm hj]
  · simp [B]
  · intro f g a b
    simp only [add, add_div, add_smul, Finset.sum_add_distrib, ← a, ← b]
  · intro c f a
    simp only [scale, mul_div_assoc, mul_smul, ← Finset.smul_sum, ← a]


def a (n : ℕ) := d.B (X*d.p n) (d.p n) / d.h n
lemma first : d.p 0 = 1 := by
  have H := d.monic 0
  simp [Monic, leadingCoeff] at H
  rw [eq_C_of_natDegree_eq_zero (d.p.natDegree_eq 0), H, map_one]
lemma tail (n : ℕ) : (X*d.p n - d.p (n+1)).degree ≤ (n : WithBot ℕ) := by
  have e : (X*d.p n).degree = (d.p (n+1)).degree := by
    rw [degree_mul, degree_X, d.p.degree_eq, d.p.degree_eq, Nat.cast_add, Nat.cast_one, add_comm]
  have h := degree_sub_lt_left e (monic_X.mul (d.monic n)).ne_zero
    ((monic_X.mul (d.monic n)).trans (d.monic (n+1)).symm)
  rw [e, d.p.degree_eq] at h
  cases E : (X*d.p n - d.p (n+1)).degree with
  | bot => exact bot_le
  | coe k => rw [E] at h; exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp h))
lemma expansion (n : ℕ) :
    X*d.p n - d.p (n+1) = ∑ i ∈ Finset.range (n+1),
      (d.B (X*d.p n) (d.p i) / d.h i) • d.p i := by
  refine (d.expand n _ (d.tail n)).trans (Finset.sum_congr rfl ?_)
  intro i hi
  simp [sub, diag, show n+1 ≠ i by have := Finset.mem_range.mp hi; omega]
lemma moveX (n i : ℕ) : d.B (X*d.p n) (d.p i) = d.B (d.p n) (X*d.p i) := by
  simp only [B, eval_mul]; congr 1; ext; ring
lemma second : d.p 1 = X - C (d.a 0) := by
  have e := d.expansion 0
  change X*d.p 0 - d.p 1 = _ at e
  simp [first, smul_eq_C_mul] at e
  simp [a, first]; linear_combination -e
/-- ana.orthogonal.recurrence.proof, part (a). -/
theorem recurrence (n : ℕ) :
    d.p (n+2) = (X-C (d.a (n+1)))*d.p (n+1) -
      C (d.h (n+1)/d.h n)*d.p n ∧ 0 < d.h (n+1)/d.h n := by
  have e := d.expansion (n+1)
  have low : ∀ i ∈ Finset.range n, d.B (X*d.p (n+1)) (d.p i) = 0 := by
    intro i hi
    rw [moveX]
    apply d.orth
    rw [degree_mul, degree_X, d.p.degree_eq, add_comm]
    exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.mp hi)
  have prev : d.B (X*d.p (n+1)) (d.p n) = d.h (n+1) := by
    have H : d.B (X*d.p n - d.p (n+1)) (d.p (n+1)) = 0 := by
      rw [sym]; exact d.orth _ _ ((d.tail n).trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)))
    rw [sub] at H
    rw [moveX, sym]
    exact sub_eq_zero.mp H
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero
    (fun i hi => by rw [low i hi]; simp), prev] at e
  refine ⟨?_, div_pos (d.pos _) (d.pos _)⟩
  simp only [smul_eq_C_mul] at e
  unfold a
  linear_combination -e

end Data
def Desc (x : ℕ → ℝ) (n : ℕ) := ∀ i j : ℕ, i < j → j < n → x j < x i
def Lists (p : ℝ[X]) (n : ℕ) (x : ℕ → ℝ) :=
  Desc x n ∧ ∀ z, eval z p = 0 ↔ ∃ i < n, x i = z

lemma enumerate {p : ℝ[X]} {n : ℕ} {x : ℕ → ℝ} (hm : p.Monic) (hd : p.natDegree = n)
    (hx : Desc x n) (hz : ∀ i < n, eval (x i) p = 0) :
    Lists p n x ∧ p = ∏ i ∈ Finset.range n, (X-C (x i)) := by
  classical
  let s := (Finset.range n).image x
  have inj : Set.InjOn x ↑(Finset.range n) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim ((hx i j l (Finset.mem_range.mp hj)).ne e.symm)
    · exact l
    exact False.elim ((hx j i l (Finset.mem_range.mp hi)).ne e)
  have hc : s.card = n := by unfold s; rw [ Finset.card_image_of_injOn inj, Finset.card_range]
  have sub : s.val ≤ p.roots := by
    apply Multiset.le_iff_subset s.nodup |>.mpr
    intro z h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (show z ∈ s from h)
    exact (mem_roots hm.ne_zero).mpr (hz i (Finset.mem_range.mp hi))
  have eq : s.val = p.roots := Multiset.eq_of_le_of_card_le sub
    ((card_roots' p).trans_eq (hd.trans hc.symm))
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · intro z
    rw [← IsRoot.def, ← mem_roots hm.ne_zero, ← eq]
    change z ∈ s ↔ _
    simp [s]
  have E := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    (by rw [← eq, hd]; exact hc)
  rw [← eq] at E
  exact E.symm.trans (Finset.prod_image inj)

lemma gaps {p : ℝ[X]} {n : ℕ} (hm : p.Monic) (hd : p.natDegree = n)
    (u : ℕ → ℝ) (hu : Desc u (n+1)) (hs : ∀ i ≤ n, 0 < (-1:ℝ)^i * eval (u i) p) :
    ∃ x, Lists p n x ∧ ∀ i < n, u (i+1) < x i ∧ x i < u i := by
  have H (i : ℕ) (hi : i < n) :
      ∃ z, z ∈ Set.Ioo (u (i+1)) (u i) ∧ eval z p = 0 := by
    have l := hs (i+1) hi
    rw [pow_succ, mul_neg_one, neg_mul, neg_pos] at l
    obtain ⟨z,hz,e⟩ := intermediate_value_Ioo (hu i (i+1) (by omega) (by omega)).le
      (f := fun z => (-1:ℝ)^i * eval z p) (by fun_prop) ⟨l,hs i hi.le⟩
    exact ⟨z,hz,(mul_eq_zero.mp e).resolve_left (by positivity)⟩
  choose! x hx he using H
  have desc : Desc x n := by
    intro i j ij hj
    have h : u j ≤ u (i+1) := by
      rcases eq_or_lt_of_le (show i+1 ≤ j from ij) with e|e
      · rw [e]
      exact (hu _ _ e (by omega)).le
    exact (hx j hj).2.trans (h.trans_lt (hx i (by omega)).1)
  exact ⟨x,(enumerate hm hd desc he).1,hx⟩

lemma signProd (x : ℕ → ℝ) (z : ℝ) (n i : ℕ) (hi : i ≤ n)
    (L : ∀ j < i, z < x j) (R : ∀ j, i ≤ j → j < n → x j < z) :
    0 < (-1:ℝ)^i * ∏ j ∈ Finset.range n, (z-x j) := by
  rw [← Nat.add_sub_of_le hi, Finset.prod_range_add, ← mul_assoc]
  apply mul_pos
  · rw [show (-1:ℝ)^i = ∏ _j ∈ Finset.range i, (-1:ℝ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_pos
    intro j hj
    rw [neg_one_mul, neg_pos, sub_neg]
    exact L j (Finset.mem_range.mp hj)
  apply Finset.prod_pos
  intro j hj
  exact sub_pos.mpr (R _ (by omega) (by have := Finset.mem_range.mp hj; omega))

lemma extremes {p : ℝ[X]} (hm : p.Monic) (a b : ℝ) :
    ∃ A B, a < A ∧ B < b ∧ 0 < eval A p ∧ 0 < (-1:ℝ)^p.natDegree * eval B p := by
  have t := p.isEquivalent_atTop_lead.eventually_pos (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [hm]; positivity)
  obtain ⟨A,hA,h⟩ := ((eventually_gt_atTop a).and t).exists
  obtain ⟨φ,hφ,e⟩ := p.isEquivalent_atBot_lead.exists_pos_eq_mul
  obtain ⟨B,hB,hb,hf,he⟩ := ((eventually_lt_atBot b).and
    ((eventually_lt_atBot 0).and (hφ.and e))).exists
  refine ⟨A,B,hA,hB,h,?_⟩
  dsimp only [Pi.mul_apply] at he
  rw [he, hm, one_mul, mul_left_comm, ← mul_pow, neg_one_mul]
  exact mul_pos hf (pow_pos (neg_pos.mpr hb) _)


def Interlaces (p q : ℝ[X]) (n : ℕ) :=
  ∃ x y, Lists p n x ∧ Lists q (n+1) y ∧ ∀ i < n, y (i+1) < x i ∧ x i < y i

structure Chain where
  p : ℕ → ℝ[X]
  a : ℕ → ℝ
  b : ℕ → ℝ
  start : p 0 = 1
  next : p 1 = X-C (a 0)
  pos : ∀ n, 0 < b (n+1)
  recu : ∀ n, p (n+2) = (X-C (a (n+1)))*p (n+1)-C (b (n+1))*p n
namespace Chain
variable (c : Chain)
lemma mon (n : ℕ) : (c.p n).Monic ∧ (c.p n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [c.start]
  | one => rw [c.next]; exact ⟨monic_X_sub_C _, natDegree_X_sub_C _⟩
  | more n h j =>
    have H := (monic_X_sub_C (c.a (n+1))).natDegree_mul j.1
    rw [natDegree_X_sub_C, j.2, Nat.add_comm 1 (n+1)] at H
    have l := (natDegree_C_mul_le (c.b (n+1)) (c.p n)).trans_lt
      (show (c.p n).natDegree < ((X-C (c.a (n+1)))*c.p (n+1)).natDegree by rw [H,h.2]; omega)
    rw [c.recu]
    exact ⟨((monic_X_sub_C (c.a (n+1))).mul j.1).sub_of_left (degree_lt_degree l),
      (natDegree_sub_eq_left_of_natDegree_lt l).trans H⟩

def Good (n : ℕ) := ∃ x, Lists (c.p n) n x ∧
  ∀ i < n, 0 < (-1:ℝ)^i * eval (x i) (c.p (n-1))
lemma advance (n : ℕ) (g : c.Good n) : c.Good (n+1) ∧ Interlaces (c.p n) (c.p (n+1)) n := by
  obtain ⟨x,hx,hs⟩ := g
  obtain ⟨m,d⟩ := c.mon (n+1)
  obtain ⟨A,B,hA,hB,pa,pb⟩ := extremes m (max (x 0) 0) (min (x (n-1)) 0)
  rw [d] at pb
  let u := fun i : ℕ => if i=0 then A else if i=n+1 then B else x (i-1)
  have mid (i : ℕ) (hi : i < n) : u (i+1) = x i := by simp [u, hi.ne]
  have des : Desc u (n+2) := by
    intro i j ij hj
    have a := (le_max_left _ _).trans_lt hA
    have b := hB.trans_le (min_le_left _ _)
    have ax (k : ℕ) (hk : k < n) : x k < A := by
      by_cases e : k=0
      · rwa [e]
      exact (hx.1 0 k (by omega) hk).trans a
    have bx (k : ℕ) (hk : k < n) : B < x k := by
      by_cases e : k=n-1
      · rwa [e]
      exact b.trans (hx.1 k (n-1) (by omega) (by omega))
    dsimp [u]
    split_ifs <;> first | omega | exact ax _ (by omega) | exact bx _ (by omega) |
      exact hx.1 _ _ (by omega) (by omega) | exact lt_trans (hB.trans_le (min_le_right _ _)) ((le_max_right _ _).trans_lt hA)

  have signs (i : ℕ) (hi : i ≤ n+1) : 0 < (-1:ℝ)^i * eval (u i) (c.p (n+1)) := by
    by_cases e : i=n+1
    · simpa [e,u] using pb
    cases i with
    | zero => simpa [u] using pa
    | succ i =>
      have l : i < n := by omega
      rw [mid i l]
      have h := hs i l
      have z := (hx.2 (x i)).2 ⟨i,l,rfl⟩
      cases n with
      | zero => omega
      | succ n =>
        rw [c.recu, eval_sub, eval_mul, z, mul_zero, eval_mul, eval_C, pow_succ]
        simp only [Nat.succ_sub_one] at h
        convert mul_pos (c.pos n) h using 1
        ring
  obtain ⟨y,hy,hyu⟩ := gaps m d u des signs
  have between (i : ℕ) (hi : i < n) : y (i+1) < x i ∧ x i < y i := by
    rw [← mid i hi]
    exact ⟨(hyu (i+1) (by omega)).2,(hyu i (by omega)).1⟩
  refine ⟨⟨y,hy,?_⟩,x,y,hx,hy,between⟩
  intro i hi
  have E := (enumerate (c.mon n).1 (c.mon n).2 hx.1
    (fun j hj => (hx.2 _).2 ⟨j,hj,rfl⟩)).2
  change 0 < (-1:ℝ)^i * eval (y i) (c.p n)
  rw [E, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  apply signProd x (y i) n i (by omega)
  · intro j hj
    have H := (between j (by omega)).1
    rcases eq_or_lt_of_le (show j+1 ≤ i from hj) with e|e
    · rwa [← e]
    exact (hy.1 _ _ e hi).trans H
  intro j hj hjn
  have H := (between j hjn).2
  rcases eq_or_lt_of_le hj with e|e
  · rwa [e]
  exact H.trans (hy.1 _ _ e (by omega))
/-- ana.orthogonal.recurrence.proof, arbitrary positive recurrence. -/
theorem interlace (n : ℕ) : Interlaces (c.p n) (c.p (n+1)) n := by
  have H (k : ℕ) : c.Good k := by
    induction k with
    | zero =>
      refine ⟨fun _ => 0, ⟨by intro i j _ h; omega, by simp [c.start]⟩, by simp⟩
    | succ k ih => exact (c.advance k ih).1
  exact (c.advance n (H n)).2

end Chain
/-- ana.orthogonal.recurrence.proof, coefficients and strict alternation for the given system. -/
theorem result (d : Data) (n : ℕ) : d.p 0 = 1 ∧ d.p 1 = X-C (d.a 0) ∧
    (d.p (n+2) = (X-C (d.a (n+1)))*d.p (n+1) - C (d.h (n+1)/d.h n)*d.p n ∧
     0 < d.h (n+1)/d.h n) ∧ Interlaces (d.p n) (d.p (n+1)) n := by
  let c : Chain := ⟨d.p,d.a,fun i => d.h i / d.h (i-1),d.first,d.second,
    fun k => (d.recurrence k).2,fun k => (d.recurrence k).1⟩
  exact ⟨d.first,d.second,d.recurrence n,c.interlace n⟩
