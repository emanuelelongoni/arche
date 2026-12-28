import Mathlib
open Finset Function
namespace Arche.Lessons.Astra.ProbEvidence3.Tickets
noncomputable section
/-- Ticket numbers are stored one lower. Every list already has distinct entries. -/
abbrev Draw (n : ℕ) := Fin n ↪ ℕ
variable {n N m : ℕ}

def embed (n N : ℕ) : (Fin n ↪ Fin N) ↪ Draw n where
  toFun x := x.trans Fin.valEmbedding
  inj' := by
    intro x y he
    ext i
    exact DFunLike.congr_fun he i

def draws (n N : ℕ) := univ.map (embed n N)

def largest (x : Draw n) : ℕ := univ.sup (fun i => x i + 1)

def mass (N : ℕ) (x : Draw n) : ℝ := if x ∈ draws n N then 1 / ((draws n N).card : ℝ) else 0

def first (i : Fin n) (x : Draw n) : ℝ := 2*((x i : ℝ)+1)-1
def mean (x : Draw n) : ℝ := 2*((∑ i, ((x i : ℝ)+1))/n)-1
def adjusted (n m : ℕ) : ℝ := ((n:ℝ)+1)/n*m-1

lemma size (n N : ℕ) : (draws n N).card = N.descFactorial n := by
  simp [draws, Fintype.card_embedding_eq]

lemma mem (x : Draw n) : x ∈ draws n N ↔ largest x ≤ N := by
  simp only [draws, mem_map, mem_univ, true_and, largest, Finset.sup_le_iff]
  constructor
  · rintro ⟨y,rfl⟩ i _
    exact (y i).isLt
  · intro h
    let y : Fin n ↪ Fin N := ⟨fun i => ⟨x i, h i trivial⟩,
      fun i j he => x.injective (congrArg Fin.val he)⟩
    exact ⟨y, rfl⟩

lemma bound (x : Draw n) : n ≤ largest x := by
  have he := (mem (N:=largest x) x).mpr le_rfl
  have hs := card_pos.mpr (show (draws n (largest x)).Nonempty from ⟨x,he⟩)
  rwa [size,Nat.descFactorial_pos] at hs


lemma first_sum (i : Fin n) (N : ℕ) :
    ∑ x ∈ draws n N, first i x = ((draws n N).card : ℝ) * N := by
  let rev : (Fin n ↪ Fin N) ≃ (Fin n ↪ Fin N) :=
    ⟨fun x => x.trans Fin.revPerm.toEmbedding, fun x => x.trans Fin.revPerm.toEmbedding,
     by intro x; ext j; simp, by intro x; ext j; simp⟩
  let f := fun y => first i (embed n N y)
  have he (y : Fin n ↪ Fin N) : f (rev y) + f y = 2 * N := by
    change 2 * (((y i).rev.val : ℝ)+1) - 1 + (2 * (((y i).val : ℝ)+1) - 1) = _
    rw [Fin.val_rev, Nat.cast_sub (y i).isLt, Nat.cast_succ]
    ring
  have hh := Finset.sum_congr (s₁:=univ) rfl (fun y _ => he y)
  rw [sum_add_distrib, rev.sum_comp f, sum_const, nsmul_eq_mul] at hh
  rw [draws, sum_map, card_map]
  change ∑ y, f y = _
  linarith

lemma mean_sum (hn : 0 < n) (N : ℕ) :
    ∑ x ∈ draws n N, mean x = ((draws n N).card : ℝ) * N := by
  have hm (x : Draw n) : mean x = (∑ i, first i x) / n := by
    simp only [mean, first, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  simp_rw [hm]
  rw [← sum_div,sum_comm]
  simp_rw [first_sum]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

lemma count_ratio (hn : 0 < n) (hm : n ≤ m) :
    ((draws n (m-1)).card : ℝ) * m = ((draws n m).card : ℝ) * (m-(n:ℝ)) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [size,size,Nat.succ_sub_one,Nat.succ_descFactorial_succ,Nat.descFactorial_succ]
  push_cast [Nat.cast_sub (show i ≤ j by omega)]
  ring

def fibre (n N m : ℕ) := (draws n N).filter (fun x => largest x = m)

lemma fibre_eq (hn : 0 < n) (hm : m ≤ N) :
    fibre n N m = draws n m \ draws n (m-1) := by
  ext x
  simp only [fibre,mem_filter,mem,mem_sdiff]
  have := bound x
  omega


def Unbiased (f : Draw n → ℝ) : Prop :=
  ∀ M : ℕ, ∑ x ∈ draws n M, f x = ((draws n M).card : ℝ) * M

lemma conditional (hn : 0 < n) {f : Draw n → ℝ} (hf : Unbiased f) (hm : n ≤ m) (hN : m ≤ N) :
    0 < (fibre n N m).card ∧ (∑ x ∈ fibre n N m, f x) / (fibre n N m).card = adjusted n m := by
  have sub : draws n (m-1) ⊆ draws n m :=
    fun x hx => (mem x).mpr (((mem x).mp hx).trans (Nat.sub_le _ _))
  have hs : ((draws n (m-1)).card : ℝ) < (draws n m).card := by
    have pos : 0 < (draws n m).card := by rwa [size,Nat.descFactorial_pos]
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ m by positivity)
    rw [count_ratio hn hm]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ (by positivity)) (by positivity)
  have hc : (draws n (m-1)).card < (draws n m).card := by exact_mod_cast hs
  rw [fibre_eq hn hN, card_sdiff_of_subset sub]
  refine ⟨Nat.sub_pos_of_lt hc, ?_⟩
  have sm := sum_sdiff (f:=f) sub
  rw [hf m,hf (m-1),Nat.cast_sub (show 1 ≤ m by omega),Nat.cast_one] at sm
  rw [Nat.cast_sub hc.le,div_eq_iff (sub_pos.mpr hs).ne',adjusted]
  have hr := count_ratio hn hm
  have hn' : 0 < (n:ℝ) := by positivity
  apply mul_left_cancel₀ hn'.ne'
  field_simp
  linear_combination (n:ℝ) * sm + hr

def expect (n N : ℕ) (f : Draw n → ℝ) : ℝ :=
  (∑ x ∈ draws n N, f x) / (draws n N).card

lemma rb (hn : 0 < n) {f : Draw n → ℝ} (hf : Unbiased f) (N : ℕ) (hN : n ≤ N) :
    expect n N f = N ∧ expect n N (fun x => adjusted n (largest x)) = N ∧
    expect n N (fun x => (adjusted n (largest x) - N)^2) ≤
      expect n N (fun x => (f x - N)^2) := by
  have pos : 0 < (draws n N).card := by rwa [size,Nat.descFactorial_pos]
  have base : expect n N f = N := by
    rw [expect,hf, mul_div_cancel_left₀ _ (by positivity)]
  have split (g : Draw n → ℝ) :
      ∑ m ∈ Icc n N, ∑ x ∈ fibre n N m, g x = ∑ x ∈ draws n N, g x :=
    sum_fiberwise_of_maps_to (g:=largest) (fun x hx =>
      mem_Icc.mpr ⟨bound x,(mem x).mp hx⟩) g
  have orth (g : ℕ → ℝ) :
      ∑ x ∈ draws n N, (f x - adjusted n (largest x)) * g (largest x) = 0 := by
    rw [← split]
    apply sum_eq_zero
    intro m hm
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
    obtain ⟨hc,he⟩ := conditional hn hf h₁ h₂
    have hh := (div_eq_iff (show ((fibre n N m).card : ℝ) ≠ 0 by positivity)).mp he
    rw [sum_congr rfl (g:= fun x => (f x - adjusted n m) * g m)
      (fun x hx => by rw [(mem_filter.mp hx).2]), ← sum_mul,sum_sub_distrib,
      sum_const,nsmul_eq_mul,hh,mul_comm (adjusted n m),sub_self,zero_mul]
  refine ⟨base,?_,?_⟩
  · have H := orth (fun _ => 1)
    simp only [mul_one,sum_sub_distrib,sub_eq_zero] at H
    rw [expect, ← H]
    exact base
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have H := orth (fun m => 2 * (adjusted n m - N))
    rw [← add_zero (∑ x ∈ draws n N, (adjusted n (largest x) - (N:ℝ))^2), ← H,
      ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    nlinarith [sq_nonneg (f x - adjusted n (largest x))]


def sample : Draw 4 := ⟨![0,1,2,29], by
  intro i j
  fin_cases i <;> fin_cases j <;> decide⟩

theorem tickets (hn : 0 < n) :
    (∃ g : ℕ → ℕ → ℝ, ∀ N ≥ n, ∀ x : Draw n, mass N x = g N (largest x) ∧
      (mass N x = if largest x ≤ N then ((N-n).factorial : ℝ) / N.factorial else 0)) ∧
    (∀ N ≥ n, ∀ i : Fin n, expect n N (first i) = N ∧ expect n N mean = N ∧
      (∀ m ∈ Icc n N, 0 < (fibre n N m).card ∧
        (∑ x ∈ fibre n N m, first i x) / (fibre n N m).card = adjusted n m ∧
        (∑ x ∈ fibre n N m, mean x) / (fibre n N m).card = adjusted n m) ∧
      expect n N (fun x => adjusted n (largest x)) = N ∧
      expect n N (fun x => (adjusted n (largest x) - N)^2) ≤
        expect n N (fun x => (first i x - N)^2) ∧
      expect n N (fun x => (adjusted n (largest x) - N)^2) ≤
        expect n N (fun x => (mean x - N)^2)) ∧
    (∀ x : Draw n, (largest x : ℝ) ≤ adjusted n (largest x)) ∧
    mean sample = 17 ∧ largest sample = 30 ∧ adjusted 4 (largest sample) = 36.5 := by
  have sm : largest sample = 30 := by decide
  refine ⟨⟨fun N m => if m ≤ N then ((N-n).factorial : ℝ) / N.factorial else 0, ?_⟩,
    ?_, ?_, ?_,sm, by rw [sm]; norm_num [adjusted]⟩
  · intro N hN x
    have hc := Nat.factorial_mul_descFactorial hN
    have hp := Nat.descFactorial_pos.mpr hN
    have e : (1:ℝ) / N.descFactorial n = ((N-n).factorial : ℝ) / N.factorial := by
      rw [div_eq_div_iff (by positivity) (by positivity),one_mul]
      exact_mod_cast hc.symm
    simp only [mass,mem,size,e,and_self]
  · intro N hN i
    obtain ⟨u,v,w⟩ := rb hn (f:=first i) (first_sum i) N hN
    obtain ⟨a,_,b⟩ := rb hn (f:=mean) (mean_sum hn) N hN
    refine ⟨u,a,?_,v,w,b⟩
    intro m hm
    obtain ⟨l,r⟩ := mem_Icc.mp hm
    exact ⟨(conditional hn (f:=first i) (first_sum i) l r).1,
      (conditional hn (f:=first i) (first_sum i) l r).2,
      (conditional hn (f:=mean) (mean_sum hn) l r).2⟩
  · intro x
    have h : (n:ℝ) ≤ largest x := by exact_mod_cast bound x
    unfold adjusted
    field_simp
    linarith
  · have hs : ∀ i, sample i = ![0,1,2,29] i := by decide
    norm_num [mean,hs,Fin.sum_univ_succ]

end
end Arche.Lessons.Astra.ProbEvidence3.Tickets
