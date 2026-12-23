import Mathlib

open Finset
open scoped Pointwise Classical
namespace Arche.Lessons.Incidence.ThreePetals
local notation "K" => ℚ
variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

omit [DecidableEq A] in
private lemma large (W : Submodule K (A → K)) :
    ∃ h : W, Module.finrank K W ≤ #{x | h.val x ≠ 0} := by
  classical
  let supp (h : W) := univ.filter fun x => h.val x ≠ 0
  let S := (univ : Finset (Finset A)).filter fun t => ∃ h : W, supp h = t
  obtain ⟨t,ht,mx⟩ := exists_max_image S card
    (show S.Nonempty from ⟨supp 0,mem_filter.mpr ⟨mem_univ _,0,rfl⟩⟩)
  obtain ⟨h,rfl⟩ := (mem_filter.mp ht).2
  have maximal (g : W) := mx (supp g) (mem_filter.mpr ⟨mem_univ _,g,rfl⟩)
  refine ⟨h,?_⟩
  let T := supp h
  let res : W →ₗ[K] (T → K) := LinearMap.pi fun i => (LinearMap.proj i.val).comp W.subtype
  have inj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot]
    apply eq_bot_iff.mpr
    intro g hg
    have zero (i) (hi : i ∈ T) : g.val i = 0 := congrFun (LinearMap.mem_ker.mp hg) ⟨i,hi⟩
    change g = 0
    by_contra ng
    obtain ⟨j,hj⟩ := Function.ne_iff.mp
      (show g.val ≠ 0 from fun e => ng (Subtype.ext e))
    have hj' : j ∉ T := fun hjt => hj (zero _ hjt)
    have sub : T ⊂ supp (h+g) := by
      constructor
      · intro i hi
        exact mem_filter.mpr ⟨mem_univ _, by
          simpa [zero i hi] using (mem_filter.mp hi).2⟩
      · intro back
        have h0 : h.val j = 0 := by simpa [T,supp] using hj'
        exact hj' (back (mem_filter.mpr ⟨mem_univ _,by simpa [h0] using hj⟩))
    exact (maximal (h+g)).not_gt (card_lt_card sub)
  have H := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi,Fintype.card_coe] at H
  exact H

-- Contract in z, then factor the remaining rank-one matrices through B ⊕ C.
private lemma diagonal {C J : Type} [Fintype C] [Fintype J]
    (u : B → A → K) (p : C → A → K) (q : J → A → K)
    (v : B → A → A → K) (w : C → A → A → K) (r : J → A → A → K)
    (d : A → K) (nd : ∀ x, d x ≠ 0)
    (D : ∀ x y z, (if x = y ∧ x = z then d x else 0) =
      (∑ i, u i x * v i y z) + (∑ i, p i y * w i x z) + ∑ i, q i z * r i x y) :
    Fintype.card A ≤ Fintype.card B + Fintype.card C + Fintype.card J := by
  classical
  let L : (A → K) →ₗ[K] (J → K) :=
    LinearMap.pi fun i => ∑ z, q i z • (LinearMap.proj z : (A → K) →ₗ[K] K)
  have dim := L.finrank_range_add_finrank_ker
  have le := (LinearMap.range L).finrank_le
  simp at dim le
  obtain ⟨h,hs⟩ := large (LinearMap.ker L)
  have kill (i) : ∑ z, h.val z * q i z = 0 := by
    simpa [L,LinearMap.sum_apply,mul_comm] using congrFun (LinearMap.mem_ker.mp h.property) i
  let P : Matrix A (B ⊕ C) K := Matrix.of fun x => Sum.elim (fun i => u i x)
    (fun i => ∑ z, h.val z * w i x z)
  let Q : Matrix (B ⊕ C) A K := Matrix.of (Sum.elim (fun i y => ∑ z, h.val z * v i y z) p)
  have eq : Matrix.diagonal (fun x => h.val x * d x) = P * Q := by
    ext x y
    calc
      _ = ∑ z, h.val z * (if x = y ∧ x = z then d x else 0) := by
        by_cases e : x = y <;> simp [e]
      _ = _ := by
        simp_rw [D,mul_add,mul_sum,sum_add_distrib]
        rw [sum_comm, sum_comm (f := fun z i => h.val z * (p i y * w i x z)),
          sum_comm (f := fun z i => h.val z * (q i z * r i x y))]
        simp_rw [← mul_assoc (h.val _) (q _ _) (r _ _ _), ← sum_mul,kill,zero_mul,sum_const_zero,add_zero]
        rw [Matrix.mul_apply,Fintype.sum_sum_type]
        simp [P,Q,mul_sum,mul_comm,mul_assoc]
  have bound := (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width
  rw [← eq,Matrix.rank_diagonal,Fintype.card_sum,Fintype.card_subtype] at bound
  have sub : (univ.filter fun x => h.val x ≠ 0) ⊆ (univ.filter fun x => h.val x * d x ≠ 0) :=
    fun x hx => mem_filter.mpr ⟨mem_univ _,mul_ne_zero (mem_filter.mp hx).2 (nd x)⟩
  have := (card_le_card sub).trans bound
  omega

variable {n : ℕ}
abbrev Row (n : ℕ) := Finset (Fin n)
def bit (x : Row n) (i : Fin n) : K := if i ∈ x then 1 else 0
def small (n : ℕ) := (univ : Finset (Row n)).filter fun x => x.card ≤ n/3
def part (k : Fin 4) (j : Fin n → Fin 4) := univ.filter fun i => j i = k
def mon (s x : Row n) : K := ∏ i : Fin n, if i ∈ s then bit x i else 1
def coeff : Fin 4 → K := ![2,-1,-1,-1]
def cf (j : Fin n → Fin 4) := ∏ i, coeff (j i)
def tensor (x y z : Row n) := ∏ i, (2 - (bit x i + bit y i + bit z i))

lemma expand (x y z : Row n) : tensor x y z =
    ∑ j : Fin n → Fin 4, cf j * mon (part 1 j) x * mon (part 2 j) y * mon (part 3 j) z := by
  have E (u v w : K) : 2-(u+v+w) =
      ∑ k : Fin 4, coeff k * (if k = 1 then u else 1) *
        (if k = 2 then v else 1) * (if k = 3 then w else 1) := by
    norm_num [Fin.sum_univ_succ,coeff]
    ring
  unfold tensor
  simp_rw [E]
  rw [Fintype.prod_sum]
  simp only [cf,mon,part,mem_filter,mem_univ,true_and,prod_mul_distrib]

lemma low (j : Fin n → Fin 4) :
    part 1 j ∈ small n ∨ part 2 j ∈ small n ∨ part 3 j ∈ small n := by
  have H : (part 1 j).card + (part 2 j).card + (part 3 j).card ≤ n := by
    simp only [part,card_filter,← sum_add_distrib]
    apply le_trans (b := ∑ _ : Fin n, 1) _ (by simp)
    apply sum_le_sum
    intro i _
    generalize j i = k
    fin_cases k <;> decide
  simp only [small,mem_filter,mem_univ,true_and]
  omega

private lemma collect (f : Fin 4) (x : Row n) (v : (Fin n → Fin 4) → K) :
    (∑ e : small n, mon e.val x * ∑ j, if e.val = part f j then v j else 0) =
      ∑ j, if part f j ∈ small n then mon (part f j) x * v j else 0 := by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  by_cases h : part f j ∈ small n
  · rw [ite_eq_left h,sum_eq_single (⟨part f j,h⟩ : small n)]
    · simp
    · intro e _ he
      rw [ite_eq_right (fun eq => he (Subtype.ext eq)),mul_zero]
    · simp
  · rw [ite_eq_right h]
    exact sum_eq_zero fun e _ => by
      rw [ite_eq_right (fun eq : e.val = part f j => h (eq ▸ e.property)),mul_zero]


def free (U : Finset (Row n)) :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, x ≠ y → x ≠ z → y ≠ z →
    ¬ (x ∩ y = x ∩ z ∧ x ∩ y = y ∩ z)

lemma equal (U : Finset (Row n)) (no : free U) (s : ℕ) (sz : ∀ x ∈ U, x.card = s)
    (x y z : U) (h : tensor x.val y.val z.val ≠ 0) : x = y ∧ x = z := by
  have same : x.val ∩ y.val = x.val ∩ z.val ∧ x.val ∩ y.val = y.val ∩ z.val := by
    have test (i : Fin n) : 2 - (bit x.val i + bit y.val i + bit z.val i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp h) i (mem_univ _)
    constructor <;> ext i <;> specialize test i <;>
      by_cases a : i ∈ x.val <;> by_cases b : i ∈ y.val <;> by_cases c : i ∈ z.val <;>
      norm_num [bit,a,b,c] at *
  have eq (a b : U) (sub : a.val ∩ b.val = a.val) : a = b :=
    Subtype.ext (eq_of_subset_of_card_le (inter_eq_left.mp sub)
      (by rw [sz _ a.property,sz _ b.property]))
  obtain ⟨l,r⟩ := same
  by_cases xy : x = y
  · subst y
    exact ⟨rfl,eq x z (by simpa using l.symm)⟩
  by_cases xz : x = z
  · subst z
    exact ⟨eq x y (by simpa using l),rfl⟩
  by_cases yz : y = z
  · subst z
    have e := eq y x (by rw [inter_comm]; simpa using r)
    exact ⟨e.symm,e.symm⟩
  exact (no _ x.property _ y.property _ z.property (fun e => xy (Subtype.ext e))
    (fun e => xz (Subtype.ext e)) (fun e => yz (Subtype.ext e)) ⟨l,r⟩).elim

set_option maxHeartbeats 600000 in
lemma slices (U : Finset (Row n)) (no : free U) (s : ℕ) (sz : ∀ x ∈ U, x.card = s) :
    U.card ≤ 3 * (small n).card := by
  let d (x : U) := tensor x.val x.val x.val
  have nd (x) : d x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    by_cases h : i ∈ x.val <;> norm_num [bit,h]
  have diag (x y z : U) : (if x = y ∧ x = z then d x else 0) = tensor x.val y.val z.val := by
    split
    · next h => rw [← h.1,← h.2]
    · next h => exact (not_ne_iff.mp (mt (equal U no s sz x y z) h)).symm
  let v (e : small n) (y z : U) := ∑ j : Fin n → Fin 4, if e.val = part 1 j then
    cf j * mon (part 2 j) y.val * mon (part 3 j) z.val else 0
  let w (e : small n) (x z : U) := ∑ j : Fin n → Fin 4, if e.val = part 2 j then
    (if part 1 j ∈ small n then 0 else cf j * mon (part 1 j) x.val * mon (part 3 j) z.val) else 0
  let r (e : small n) (x y : U) := ∑ j : Fin n → Fin 4, if e.val = part 3 j then
    (if part 1 j ∈ small n ∨ part 2 j ∈ small n then 0 else
      cf j * mon (part 1 j) x.val * mon (part 2 j) y.val) else 0
  rw [← Fintype.card_coe,← Fintype.card_coe]
  let m (e : small n) (x : U) := mon e.val x.val
  rw [show 3 * Fintype.card (small n) = Fintype.card (small n) +
    Fintype.card (small n) + Fintype.card (small n) by omega]
  apply diagonal m m m v w r d nd
  unfold m
  intro x y z
  unfold v w r
  rw [diag,expand,collect,collect,collect,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have := low j
  split_ifs <;> first | ring1 | tauto


def M (n : ℕ) := ∑ k ∈ range (n/3+1), n.choose k

lemma count (n : ℕ) : (small n).card = M n := by
  have eq : small n = univ.filter (fun x : Row n => x.card ∈ range (n/3+1)) := by
    ext x
    simp [small]
  rw [eq,← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro k _
  have level : univ.filter (fun x : Row n => x.card = k) = powersetCard k univ := by
    ext x
    simp
  rw [level,card_powersetCard,card_univ,Fintype.card_fin]

lemma estimate (n : ℕ) : (M n : ℝ) ≤ (1.89 : ℝ)^n := by
  have gen (t : ℝ) (ht : 0 < t) (le : t ≤ 1) :
      t^(n/3)*(M n : ℝ) ≤ (t+1)^n := by
    unfold M
    rw [Nat.cast_sum,mul_sum,add_pow]
    apply le_trans (b := ∑ k ∈ range (n/3+1), t^k * 1^(n-k) * (n.choose k : ℝ))
    · apply sum_le_sum
      intro i hi
      rw [one_pow,mul_one]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one ht.le le (Nat.le_of_lt_succ (mem_range.mp hi))) (by positivity)
    · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
  have aux := gen (1/2) (by norm_num) (by norm_num)
  rw [one_div, inv_pow, inv_mul_le_iff₀ (by positivity)] at aux
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
  calc
    _ ≤ _ := pow_le_pow_left₀ (by positivity) aux 3
    _ = (2:ℝ)^(n/3*3) * (((2:ℝ)⁻¹ + 1)^3)^n := by
      rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,Nat.mul_comm n 3]
    _ ≤ (2:ℝ)^n * (((2:ℝ)⁻¹ + 1)^3)^n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    _ ≤ ((1.89:ℝ)^3)^n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm]

/-- comb.incidence.three-petals.proof. -/
theorem three (F : Finset (Row n)) (no : free F) :
    F.card ≤ 3*(n+1)*M n ∧
    ((3*(n+1)*M n : ℕ) : ℝ) ≤ 3*((n:ℝ)+1)*(1.89:ℝ)^n := by
  constructor
  · have all : F.filter (fun x => x.card ∈ range (n+1)) = F := by
      apply filter_true_of_mem
      intro x _
      exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ x))
    calc
      _ = ∑ s ∈ range (n+1), (F.filter fun x => x.card = s).card := by
        rw [sum_card_fiberwise_eq_card_filter,all]
      _ ≤ ∑ _s ∈ range (n+1), 3*(small n).card := by
        apply sum_le_sum
        intro s _
        apply slices _ _ s (fun _ hx => (mem_filter.mp hx).2)
        intro x hx y hy z hz
        exact no x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
      _ = _ := by simp [count]; ring
  · push_cast
    exact mul_le_mul_of_nonneg_left (estimate n) (by positivity)

end Arche.Lessons.Incidence.ThreePetals
