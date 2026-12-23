import Mathlib
import Arche.Lessons.MarkovChains.Kac

namespace Arche.Lessons.MarkovChains.Ehrenfest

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

open Filter Topology
variable {N : ℕ}
abbrev State (n : ℕ) := Fin (n+1)
noncomputable def weight (N : ℕ) (i : State N) : ℝ := N.choose i.val / (2:ℝ)^N
noncomputable def chain (N : ℕ) : Matrix (State N) (State N) ℝ :=
  Matrix.of fun i j =>
    (if j.val+1 = i.val then (i.val:ℝ)/N else 0) +
    (if i.val+1 = j.val then ((N:ℝ)-i.val)/N else 0)

lemma step (f : ℕ → ℝ) (i : State N) :
    ∑ j, chain N i j * f j.val =
    (i.val:ℝ)/N * f (i.val-1) + ((N:ℝ)-i.val)/N * f (i.val+1) := by
  simp only [chain,of_apply,add_mul,sum_add_distrib]
  congr 1
  · by_cases h : i.val = 0
    · simp [h]
    let j : State N := ⟨i.val-1,by omega⟩
    rw [sum_eq_single j]
    · simp [j,show i.val-1+1 = i.val by omega]
    · intro k _ ne
      have : k.val+1 ≠ i.val := by intro e; exact ne (Fin.ext (by unfold j; simp; omega))
      simp [this]
    · simp
  · by_cases h : i.val = N
    · have no (j : State N) : N+1 ≠ j.val := by omega
      simp [h,no]
    let j : State N := ⟨i.val+1,by omega⟩
    rw [sum_eq_single j]
    · simp [j]
    · intro k _ ne
      have : i.val+1 ≠ k.val := by intro e; exact ne (Fin.ext e.symm)
      simp [this]
    · simp

lemma stochastic (hn : 0 < N) : Stoch (chain N) := by
  constructor
  · intro i j
    have le : (i.val:ℝ) ≤ N := by exact_mod_cast (show i.val ≤ N by omega)
    simp only [chain,of_apply]
    split_ifs <;> exact add_nonneg (by positivity) (by positivity)
  · intro i
    have h := step (N:=N) (fun _ => 1) i
    simp only [mul_one] at h
    rw [h,← add_div,add_sub_cancel,div_self (by positivity)]

lemma up (i j : State N) (e : i.val+1 = j.val) :
    weight N i * chain N i j = weight N j * chain N j i := by
  have ne : j.val+1 ≠ i.val := by omega
  have eq : (N.choose (i.val+1):ℝ) * (i.val+1:ℝ) =
      (N.choose i.val:ℝ) * ((N:ℝ)-i.val) := by
    rw [← Nat.cast_sub (show i.val ≤ N by omega)]
    exact_mod_cast Nat.choose_succ_right_eq N i.val
  simp only [weight,chain,of_apply,ne,e,↓reduceIte,zero_add,add_zero]
  rw [← e,Nat.cast_add,Nat.cast_one]
  rw [div_mul_div_comm,div_mul_div_comm,eq]

lemma reachable (hn : 0 < N) (i j : State N) :
    ∃ t : ℕ, 0 < (chain N ^ t) i j := by
  have go (x y : State N) (e : x.val+1 = y.val) :
      0 < chain N x y ∧ 0 < chain N y x := by
    have ne : y.val+1 ≠ x.val := by omega
    have lt : (x.val:ℝ) < N := by exact_mod_cast (show x.val < N by omega)
    have py : 0 < y.val := by omega
    simp only [chain,of_apply,ne,e,↓reduceIte,zero_add,add_zero]
    exact ⟨div_pos (sub_pos.mpr lt) (by positivity),by positivity⟩
  have both (x : State N) :
      (∃ t : ℕ, 0 < (chain N ^ t) 0 x) ∧ (∃ t : ℕ, 0 < (chain N ^ t) x 0) := by
    induction x using Fin.induction with
    | zero => exact ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩
    | succ k ih =>
      obtain ⟨⟨m,hm⟩,⟨n,h⟩⟩ := ih
      obtain ⟨a,b⟩ := go k.castSucc k.succ rfl
      rw [← pow_one (chain N)] at a b
      exact ⟨⟨m+1,joinPos (stochastic hn) hm a⟩,⟨1+n,joinPos (stochastic hn) b h⟩⟩
  obtain ⟨m,hm⟩ := (both i).2
  obtain ⟨n,h⟩ := (both j).1
  exact ⟨m+n,joinPos (stochastic hn) hm h⟩

lemma drift (hn : 0 < N) (p : State N → ℝ) (hp : ∑ i, p i = 1) :
    (∑ j, (p ᵥ* chain N) j * j.val) - (N:ℝ)/2 =
    (1-2/(N:ℝ))*((∑ i, p i * i.val) - (N:ℝ)/2) := by
  have localEq (i : State N) : ∑ j, chain N i j * (j.val:ℝ) =
      1 + (1-2/(N:ℝ))*i.val := by
    rw [step (fun n => (n:ℝ))]
    by_cases h : i.val = 0
    · simp [h,div_self (show (N:ℝ) ≠ 0 by positivity)]
    rw [Nat.cast_sub (by omega : 1 ≤ i.val),Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  simp only [vecMul,dotProduct,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,localEq,mul_add,mul_one,sum_add_distrib,hp]
  simp_rw [mul_left_comm (p _) (1-2/(N:ℝ)),← mul_sum]
  field_simp
  ring

lemma oscillates (hn : 0 < N) (a : State N) :
    ¬ ∃ p : State N → ℝ, ∀ j, Tendsto (fun t : ℕ => (chain N ^ t) a j) atTop (𝓝 (p j)) := by
  let s := fun i : State N => (-1:ℝ)^i.val
  have flip (i j : State N) : chain N i j * s j = chain N i j * (-s i) := by
    by_cases h : j.val+1 = i.val
    · simp [s,← h,pow_succ]
    by_cases e : i.val+1 = j.val
    · simp [s,← e,pow_succ]
    simp [chain,h,e]
  let m := fun t : ℕ => ∑ j, (chain N ^ t) a j * s j
  have next (t) : m (t+1) = -m t := by
    unfold m
    simp only [pow_succ,Matrix.mul_apply,sum_mul,mul_assoc,flip]
    rw [sum_comm]
    simp only [← mul_sum,← sum_mul,(stochastic hn).2,one_mul,mul_neg,sum_neg_distrib]
  have mag (t) : |m t| = 1 := by
    induction t with
    | zero => simp [m,Matrix.one_apply,s]
    | succ t ih => rw [next,abs_neg,ih]
  rintro ⟨p,hp⟩
  let L := ∑ j, p j * s j
  have lim : Tendsto m atTop (𝓝 L) :=
    tendsto_finsetSum _ fun j _ => (hp j).mul_const (s j)
  have shift : Tendsto (fun t => m (t+1)) atTop (𝓝 L) :=
    lim.comp (tendsto_add_atTop_nat 1)
  simp only [next] at shift
  have z : L = -L := tendsto_nhds_unique shift lim.neg
  have h := lim.abs
  simp only [mag,show L = 0 by linarith,abs_zero] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

noncomputable def model (hn : 0 < N) : Kac.Chain (State N) :=
  ⟨chain N,(stochastic hn).1,(stochastic hn).2⟩

lemma paths (hn : 0 < N) (i j : State N) : Kac.Reach (model hn) i j := by
  obtain ⟨t,h⟩ := reachable hn i j
  induction t generalizing j with
  | zero =>
    by_cases e : i = j
    · subst j; exact .refl
    simp [e] at h
  | succ t ih =>
    rw [pow_succ,Matrix.mul_apply] at h
    obtain ⟨x,hx⟩ : ∃ x, 0 < (chain N ^ t) i x * chain N x j := by
      by_contra! hneg
      exact h.not_ge (sum_nonpos fun x _ => hneg x)
    rcases mul_pos_iff.mp hx with ⟨u,v⟩|⟨u,_⟩
    · exact .tail (ih x u) v
    · exact False.elim (u.not_ge ((powers (stochastic hn) t).1 i x))

-- A is the set of fleas on dog one. Count the choices sending the count to j.
lemma fleaCount (A : Finset (Fin N)) (j : State N) :
    (∑ x : Fin N, if (if x ∈ A then j.val+1 = A.card else A.card+1 = j.val)
      then (1:ℝ)/N else 0) = chain N ⟨A.card,by
        have h := card_le_univ A
        simp at h
        omega⟩ j := by
  have splitChoice (x : Fin N) :
      (if (if x ∈ A then j.val+1 = A.card else A.card+1 = j.val)
        then (1:ℝ)/N else 0) =
      (if x ∈ A then (if j.val+1 = A.card then (1:ℝ)/N else 0) else 0) +
      (if x ∈ Aᶜ then (if A.card+1 = j.val then (1:ℝ)/N else 0) else 0) := by
    by_cases h : x ∈ A <;> simp [h]
  have le : A.card ≤ N := by simpa using card_le_univ A
  simp only [splitChoice,sum_add_distrib]
  rw [← sum_filter,← sum_filter (p := fun x => x ∈ Aᶜ)]
  simp only [filter_mem_eq_inter,univ_inter,
    sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub le,chain,of_apply]
  split_ifs <;> ring

lemma limitMean (h : 2 ≤ N) (p : State N → ℝ) (hp : ∑ i, p i = 1) :
    Tendsto (fun t : ℕ => ∑ j, (p ᵥ* (chain N ^ t)) j * j.val) atTop (𝓝 ((N:ℝ)/2)) := by
  have hn : 0 < N := by omega
  let r := 1-2/(N:ℝ)
  let m := fun t : ℕ => ∑ j, (p ᵥ* (chain N ^ t)) j * j.val
  have recEq (t : ℕ) : m (t+1) - (N:ℝ)/2 = r*(m t - (N:ℝ)/2) := by
    unfold m
    rw [pow_succ,← vecMul_vecMul]
    apply drift hn
    simp only [vecMul,dotProduct]
    rw [sum_comm]
    simp only [← mul_sum,(powers (stochastic hn) t).2,mul_one,hp]
  have form (t : ℕ) : m t = r^t * (m 0 - (N:ℝ)/2) + (N:ℝ)/2 := by
    induction t with
    | zero => ring
    | succ t ih => rw [pow_succ]; nlinarith [recEq t, congrArg (r * ·) ih]
  have low : 0 ≤ r := sub_nonneg.mpr ((div_le_one (by positivity : (0:ℝ)<N)).mpr
    (by exact_mod_cast h))
  have hi : r < 1 := sub_lt_self _ (by positivity)
  change Tendsto m _ _
  rw [funext form]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one low hi).mul_const
    (m 0 - (N:ℝ)/2)).add_const ((N:ℝ)/2)

/-- prob.chains.eg-ehrenfest -/
theorem ehrenfest (hn : 0 < N) :
    Stoch (chain N) ∧ (∑ i, weight N i) = 1 ∧ weight N ᵥ* chain N = weight N ∧
    (∀ i j, ∃ t : ℕ, 0 < (chain N ^ t) i j) ∧ (∑' t, Kac.later (model hn) {0} t 0) = 2^N ∧ (10:ℝ)^30 < 2^100 ∧
    (∀ p : State N → ℝ, ∑ i, p i = 1 →
      (∑ j, (p ᵥ* chain N) j * j.val) - (N:ℝ)/2 =
      (1-2/(N:ℝ))*((∑ i, p i * i.val) - (N:ℝ)/2)) ∧
    (2 ≤ N → ∀ p : State N → ℝ, ∑ i, p i = 1 →
      Tendsto (fun t : ℕ => ∑ j, (p ᵥ* (chain N ^ t)) j * j.val) atTop (𝓝 ((N:ℝ)/2))) ∧
    ∀ a : State N, ¬ ∃ p : State N → ℝ,
      ∀ j, Tendsto (fun t : ℕ => (chain N ^ t) a j) atTop (𝓝 (p j)) := by
  have norm : ∑ i, weight N i = 1 := by
    unfold weight
    rw [← sum_div,← Nat.cast_sum,Fin.sum_univ_eq_sum_range (fun i => N.choose i),
      Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity)]
  have bal (i j : State N) : weight N i * chain N i j = weight N j * chain N j i := by
    by_cases h : i.val+1 = j.val
    · exact up i j h
    by_cases e : j.val+1 = i.val
    · exact (up j i e).symm
    simp [chain,h,e]
  have stat : weight N ᵥ* chain N = weight N := by
    funext j
    change ∑ i, weight N i * chain N i j = weight N j
    simp only [fun i => bal i j,← mul_sum,(stochastic hn).2,mul_one]
  obtain ⟨π,_,uniq,retEq⟩ := Kac.kac (model hn) (paths hn)
  have eq := uniq (weight N) ⟨fun i => by unfold weight; positivity,norm,congrFun stat⟩
  have ret := (retEq 0).1
  rw [← eq] at ret
  simp [weight] at ret
  exact ⟨stochastic hn,norm,stat,reachable hn,ret.symm,by norm_num,drift hn,limitMean,oscillates hn⟩

end Arche.Lessons.MarkovChains.Ehrenfest


