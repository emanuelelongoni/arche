import Mathlib

namespace Arche.Lessons.MarkovChains.Aperiodic

open Matrix Finset
variable {S : Type} [Fintype S] [DecidableEq S]

def Stoch (P : Matrix S S ℝ) :=
  (∀ i j, 0 ≤ P i j) ∧ ∀ i, ∑ j, P i j = 1

lemma powers {P : Matrix S S ℝ} (h : Stoch P) (n : ℕ) : Stoch (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    constructor
    · intro i j
      rw [Matrix.one_apply]
      split <;> norm_num
    · intro i
      simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    constructor
    · intro i j
      exact sum_nonneg fun k _ => mul_nonneg (ih.1 i k) (h.1 k j)
    · intro i
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp only [← mul_sum, h.2, mul_one, ih.2]

lemma joinPos {P : Matrix S S ℝ} (h : Stoch P) {m n : ℕ} {a b c : S}
    (u : 0 < (P^m) a b) (v : 0 < (P^n) b c) : 0 < (P^(m+n)) a c := by
  rw [pow_add, Matrix.mul_apply]
  exact sum_pos' (fun i _ => mul_nonneg ((powers h m).1 a i) ((powers h n).1 i c))
    ⟨b,mem_univ _,mul_pos u v⟩

omit [DecidableEq S] in
lemma posTerm {f : S → ℝ} (h : 0 < ∑ i, f i) : ∃ i, 0 < f i := by
  by_contra! hn
  exact h.not_ge (sum_nonpos fun i _ => hn i)

lemma eventual (D : ℕ → Prop) (start : ∃ t, D t) (pos : ∀ t, D t → 0 < t)
    (add : ∀ s t, D s → D t → D (s+t))
    (cop : ∀ d : ℕ, (∀ t, D t → d ∣ t) → d ≤ 1) :
    ∃ b, 0 < b ∧ ∀ n ≥ b, D n := by
  classical
  have multiples (s : ℕ) (hs : D s) (k : ℕ) (hk : 0 < k) : D (k*s) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [Nat.succ_mul]
      by_cases e : k = 0
      · simpa [e]
      exact add _ _ (ih (by omega)) hs
  obtain ⟨u,hu⟩ := start
  have diff : ∃ d : ℕ, 0 < d ∧ ∃ s, D s ∧ D (s+d) :=
    ⟨u,pos u hu,u,hu,add u u hu hu⟩
  let d := Nat.find diff
  obtain ⟨hd,s,hs,hsd⟩ := Nat.find_spec diff
  change 0 < d at hd
  change D (s+d) at hsd
  have small : d ≤ 1 := by
    apply cop
    intro t ht
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    have hr := Nat.mod_lt t hd
    let q := t/d
    have eq : d*q + t%d = t := Nat.div_add_mod t d
    have e : (q+1)*s+t+(d-t%d) = (q+1)*(s+d) := by
      rw [Nat.mul_add, Nat.add_mul q 1 d, one_mul, Nat.mul_comm q d]
      omega
    have bad : d ≤ d-t%d := Nat.find_min' diff
      ⟨by omega,_,add _ _ (multiples s hs (q+1) (Nat.succ_pos q)) ht,
       e.symm ▸ multiples (s+d) hsd (q+1) (Nat.succ_pos q)⟩
    omega
  rw [show d = 1 by omega] at hsd
  have hp := pos s hs
  refine ⟨s*s,by positivity,?_⟩
  intro n hn
  let q := n/s
  let r := n%s
  have hq : s ≤ q := (Nat.le_div_iff_mul_le hp).mpr hn
  have hr : r < s := Nat.mod_lt _ hp
  have e : n = (q-r)*s+r*(s+1) := by
    rw [Nat.sub_mul, Nat.mul_add, mul_one]
    have := Nat.mul_le_mul_right s (show r ≤ q by omega)
    have eq : q*s+r = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n s
    omega
  rw [e]
  by_cases z : r = 0
  · simpa [z] using multiples s hs q (by omega)
  exact add _ _ (multiples s hs _ (by omega)) (multiples _ hsd _ (by omega))

/-- prob.chains.aperiodic.proof -/
theorem criterion [Nonempty S] (P : Matrix S S ℝ) (h : Stoch P) :
    (∃ m : ℕ, 0 < m ∧ ∀ x y, 0 < (P^m) x y) ↔
    (∀ x y, ∃ t : ℕ, 0 < (P^t) x y) ∧
    ∃ a, ∀ d : ℕ, (∀ t : ℕ, 0 < t ∧ 0 < (P^t) a a → d ∣ t) → d ≤ 1 := by
  constructor
  · rintro ⟨m,hm,p⟩
    have next (x y : S) : 0 < (P^(m+1)) x y := by
      obtain ⟨i,hi⟩ := posTerm (show 0 < ∑ j, P x j by rw [h.2]; norm_num)
      rw [add_comm]
      exact joinPos h (by simpa using hi : 0 < (P^1) x i) (p i y)
    obtain ⟨a⟩ := ‹Nonempty S›
    refine ⟨fun x y => ⟨m,p x y⟩,a,fun d hd => ?_⟩
    exact Nat.le_of_dvd Nat.one_pos ((Nat.dvd_add_right (hd m ⟨hm,p a a⟩)).mp
      (hd (m+1) ⟨by omega,next a a⟩))
  · rintro ⟨reach,a,cop⟩
    choose i hi using fun x => reach x a
    choose j hj using reach a
    obtain ⟨x,hx⟩ := posTerm (show 0 < ∑ y, P a y by rw [h.2]; norm_num)
    obtain ⟨b,hb,large⟩ := eventual (fun t => 0 < t ∧ 0 < (P^t) a a)
      ⟨1+i x,by omega,joinPos h (by simpa using hx : 0 < (P^1) a x) (hi x)⟩
      (fun _ ht => ht.1) (fun _ _ u v => ⟨add_pos u.1 v.1,joinPos h u.2 v.2⟩) cop
    let k := univ.sup i + univ.sup j
    let m := b+2*k
    refine ⟨m,by unfold m; omega,?_⟩
    intro u v
    have hu : i u ≤ k := le_trans (le_sup (mem_univ u)) (Nat.le_add_right _ _)
    have hv : j v ≤ k := le_trans (le_sup (mem_univ v)) (Nat.le_add_left _ _)
    have mid := (large (m-i u-j v) (by unfold m; omega)).2
    have path := joinPos h (joinPos h (hi u) mid) (hj v)
    rwa [show i u+(m-i u-j v)+j v = m by unfold m; omega] at path

end Arche.Lessons.MarkovChains.Aperiodic
