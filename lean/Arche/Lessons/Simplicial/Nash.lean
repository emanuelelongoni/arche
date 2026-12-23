import Mathlib
import Arche.Lessons.Simplicial.SpernerDoors
import Arche.Lessons.Simplicial.SpernerChains
import Arche.Lessons.Simplicial.Brouwer

noncomputable section
namespace Arche.Lessons.Simplicial.Nash
open Classical Finset
variable {P : Type} [Fintype P] {S : P → Type} [∀ i, Fintype (S i)]
abbrev Profile (S : P → Type) := ∀ i, S i → ℝ
abbrev Game (S : P → Type) := P → (∀ i, S i) → ℝ

-- Work with the set-valued simplex, so the product lives in a vector space.
set_option linter.deprecated false in
def strategies (S : P → Type) [∀ i, Fintype (S i)] : Set (Profile S) :=
  Set.univ.pi fun i => stdSimplex ℝ (S i)

variable (u : Game S)
def payoff (p : Profile S) (i : P) :=
  ∑ s : ∀ j, S j, u i s * ∏ j, p j (s j)

def purePay (p : Profile S) (i : P) (a : S i) :=
  payoff u (Function.update p i (Pi.single a 1)) i

lemma replace (p : Profile S) (i : P) (q : S i → ℝ) :
    payoff u (Function.update p i q) i =
    ∑ s : ∀ j, S j, u i s * (q (s i) * ∏ j ∈ univ.erase i, p j (s j)) := by
  apply sum_congr rfl
  intro s _
  congr 1
  rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (mem_erase.mp hj).1]

lemma meanPay (p : Profile S) (i : P) (q : S i → ℝ) :
    payoff u (Function.update p i q) i = ∑ a, q a * purePay u p i a := by
  simp only [purePay,replace,Finset.mul_sum]
  rw [sum_comm (s := (univ : Finset (S i)))]
  apply sum_congr rfl
  intro s _
  rw [sum_eq_single (s i)]
  · simp; ring
  · intro a _ ha
    simp [Pi.single_eq_of_ne (Ne.symm ha)]
  simp

def gain (p : Profile S) (i : P) (a : S i) :=
  max 0 (purePay u p i a - payoff u p i)
def shift (p : Profile S) : Profile S := fun i a =>
  (p i a + gain u p i a) / (1 + ∑ b, gain u p i b)

lemma denom (p : Profile S) (i : P) : 0 < 1 + ∑ b, gain u p i b :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => le_max_left _ _)

lemma stable (p : strategies S) : shift u p ∈ strategies S := by
  intro i _
  obtain ⟨hn,hs⟩ := p.property i (Set.mem_univ _)
  constructor
  · intro a
    exact div_nonneg (add_nonneg (hn a) (le_max_left _ _)) (denom u p i).le
  simp only [shift,← Finset.sum_div,sum_add_distrib,hs]
  exact div_self (denom u p i).ne'

lemma continuousShift : Continuous (shift u) := by
  have cg (i : P) (a : S i) : Continuous (fun p => gain u p i a) := by
    simp only [gain,purePay,payoff]
    fun_prop
  apply continuous_pi
  intro i
  apply continuous_pi
  intro a
  exact (((continuous_apply a).comp (continuous_apply i)).add (cg i a)).div
    (continuous_const.add (continuous_finsetSum _ (fun b _ => cg i b)))
    (fun p => (denom u p i).ne')

set_option linter.deprecated false in
lemma fixed [∀ i, Nonempty (S i)] :
    ∃ p : strategies S, shift u p = p.val := by
  have ne : (strategies S).Nonempty :=
    ⟨fun i => Pi.single (Classical.arbitrary (S i)) 1,
      fun i _ => single_mem_stdSimplex ℝ _⟩
  have hc : IsCompact (strategies S) := isCompact_univ_pi fun i =>
    isCompact_stdSimplex ℝ (S i)
  have hv : Convex ℝ (strategies S) := convex_pi fun i _ => convex_stdSimplex ℝ (S i)
  obtain ⟨p,hp⟩ := Brouwer.brouwer ne hc hv (fun p => ⟨shift u p,stable u p⟩)
    (((continuousShift u).comp continuous_subtypeVal).subtype_mk _)
  exact ⟨p,congrArg Subtype.val hp⟩

lemma supported (p : strategies S) (i : P) :
    ∃ a, 0 < p.val i a ∧ gain u p i a = 0 := by
  obtain ⟨hn,hs⟩ := p.property i (Set.mem_univ _)
  have eq := meanPay u p i (p.val i)
  rw [Function.update_eq_self] at eq
  by_contra! h
  have better (a) (ha : 0 < p.val i a) : payoff u p i < purePay u p i a := by
    by_contra! bad
    exact h a ha (max_eq_left (sub_nonpos.mpr bad))
  obtain ⟨a,ha,pa⟩ := exists_lt_of_sum_lt
    (show ∑ _ : S i, (0:ℝ) < ∑ b, p.val i b by simp [hs])
  have lt : ∑ b, p.val i b * payoff u p i < ∑ b, p.val i b * purePay u p i b := by
    apply sum_lt_sum
    · intro b _
      rcases (hn b).eq_or_lt with e|hb
      · simp [← e]
      exact (mul_lt_mul_of_pos_left (better b hb) hb).le
    exact ⟨a,ha,mul_lt_mul_of_pos_left (better a pa) pa⟩
  rw [← sum_mul,hs,one_mul,← eq] at lt
  exact lt_irrefl _ lt

lemma noGain (p : strategies S) (hp : shift u p = p.val) (i : P) (b : S i) :
    purePay u p i b ≤ payoff u p i := by
  obtain ⟨a,ha,zero⟩ := supported u p i
  have eq := congrFun (congrFun hp i) a
  simp only [shift,zero,add_zero,div_eq_iff (denom u p i).ne'] at eq
  have one : 1 + ∑ t, gain u p i t = 1 :=
    mul_left_cancel₀ ha.ne' (eq.symm.trans (mul_one _).symm)
  have bound := single_le_sum (f := gain u p i) (fun _ _ => le_max_left _ _) (mem_univ b)
  have h : gain u p i b ≤ 0 := by linarith
  exact sub_nonpos.mp ((le_max_right _ _).trans h)

/-- top.simplicial.nash.proof, arbitrary finite nonempty move sets and real payoffs. -/
theorem nash [Nonempty P] [∀ i, Nonempty (S i)] :
    ∃ p : strategies S, ∀ i (q : S i → ℝ), (∀ a, 0 ≤ q a) → ∑ a, q a = 1 →
      payoff u (Function.update p.val i q) i ≤ payoff u p i := by
  obtain ⟨p,hp⟩ := fixed u
  refine ⟨p,fun i q hq hs => ?_⟩
  rw [meanPay]
  calc
    _ ≤ ∑ a, q a * payoff u p i := sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (noGain u p hp i a) (hq a)
    _ = _ := by rw [← sum_mul,hs,one_mul]


end Arche.Lessons.Simplicial.Nash
