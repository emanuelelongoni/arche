import Mathlib

namespace Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Pairs

open Equiv Equiv.Perm Finset

abbrev Pair (n : ℕ) := Σ _ : Fin n, Fin n

variable {n : ℕ}

def inversions (σ : Perm (Fin n)) := (finPairsLT n).filter fun z => σ z.1 < σ z.2
def r (σ : Perm (Fin n)) := (inversions σ).card

def twice (σ τ : Perm (Fin n)) :=
  ((inversions τ).filter fun z => σ (τ z.2) < σ (τ z.1)).card

lemma sum_eq (σ : Perm (Fin n)) : r σ =
    ∑ z ∈ finPairsLT n, if σ z.1 < σ z.2 then 1 else 0 := by
  simp [r,inversions]

lemma reindex {R : Type*} [CommMonoid R] (τ : Perm (Fin n)) (f : Pair n → R) :
    ∏ z ∈ finPairsLT n, f (signBijAux τ z) = ∏ z ∈ finPairsLT n, f z :=
  prod_bij (fun z _ => signBijAux τ z) signBijAux_mem
    (fun _ hx _ hy e => signBijAux_injOn hx hy e) (fun z hz => by
        obtain ⟨x,hx,e⟩ := signBijAux_surj (f := τ) z hz
        exact ⟨x,hx,e⟩) (fun _ _ => rfl)

theorem pairs (σ τ : Perm (Fin n)) : r (σ * τ) = r σ + r τ - 2*twice σ τ := by
  let f (z : Pair n) := if σ z.1 < σ z.2 then 1 else 0
  have re : ∑ z ∈ finPairsLT n, f (signBijAux τ z) = ∑ z ∈ finPairsLT n, f z :=
    sum_bij (fun z _ => signBijAux τ z) signBijAux_mem
      (fun _ hx _ hy e => signBijAux_injOn hx hy e) (fun z hz => by
        obtain ⟨x,hx,e⟩ := signBijAux_surj (f := τ) z hz
        exact ⟨x,hx,e⟩) (fun _ _ => rfl)
  have d : twice σ τ = ∑ z ∈ finPairsLT n,
      if τ z.1 < τ z.2 ∧ σ (τ z.2) < σ (τ z.1) then 1 else 0 := by
    simp [twice,inversions,filter_filter]
  suffices r (σ * τ) + 2*twice σ τ = r σ + r τ by omega
  rw [sum_eq,sum_eq,sum_eq,d,← re,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  have ne := (mem_finPairsLT.mp hz).ne
  have a := τ.injective.ne ne
  have b := σ.injective.ne a
  simp only [f,signBijAux,mul_apply]
  rcases a.lt_or_gt with h|h <;> rcases b.lt_or_gt with g|g <;>
    simp [h,h.not_gt,g,g.not_gt]

theorem sign_r (σ : Perm (Fin n)) : sign σ = (-1 : ℤˣ)^r σ := by
  have aux : sign σ = signAux σ := by
    induction σ using swap_induction_on' with
    | one => rw [map_one,signAux_one]
    | mul_swap σ x y h ih => rw [map_mul,signAux_mul,ih,sign_swap h,signAux_swap h]
  rw [aux,r,← prod_const,signAux,inversions,prod_filter]
  apply prod_congr rfl
  intro z hz
  have ne := σ.injective.ne (mem_finPairsLT.mp hz).ne
  simp only [le_iff_lt_or_eq,or_iff_left ne.symm]

def delta {R : Type*} [CommRing R] (x : Fin n → R) :=
  ∏ z ∈ finPairsLT n, (x z.1 - x z.2)

theorem difference_product {R : Type*} [CommRing R] (x : Fin n → R) (σ : Perm (Fin n)) :
    delta (x ∘ σ) = (-1 : R)^r σ * delta x := by
  rw [delta,delta,← reindex σ (fun z => x z.1 - x z.2),r,← prod_const,
    inversions,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  intro z hz
  have ne := σ.injective.ne (mem_finPairsLT.mp hz).ne
  rcases ne.lt_or_gt with h|h
  · simp [signBijAux,h,h.not_gt]
  · simp [signBijAux,h,h.not_gt]

lemma inv_mem (σ : Perm (Fin n)) (x y : Fin n) :
    (⟨x,y⟩ : Pair n) ∈ inversions σ ↔ y < x ∧ σ x < σ y :=
  mem_filter.trans (and_congr_left' mem_finPairsLT)

theorem exchange_reverses (a b : Fin n) (h : a < b) :
    r (swap a b) = 2 * (b.val - a.val) - 1 := by
  let f : Fin n → Pair n := fun i => ⟨b,i⟩
  let g : Fin n → Pair n := fun j => ⟨j,a⟩
  have eq : inversions (swap a b) = (Ico a b).image f ∪ (Ioo a b).image g := by
    ext ⟨x,y⟩
    rw [inv_mem]
    simp only [mem_union,mem_image,mem_Ico,mem_Ioo,
      f,g,Sigma.mk.inj_iff,heq_eq_eq,swap_apply_def]
    grind
  have dis : Disjoint ((Ico a b).image f) ((Ioo a b).image g) := by
    rw [disjoint_left]
    intro z hz he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨j,hj,e⟩ := mem_image.mp he
    exact (mem_Ioo.mp hj).2.ne (congrArg Sigma.fst e)
  rw [r,eq,card_union_of_disjoint dis,
    card_image_of_injective _ (show Function.Injective f from fun _ _ e => congrArg Sigma.snd e),
    card_image_of_injective _ (show Function.Injective g from fun _ _ e => congrArg Sigma.fst e),
    Fin.card_Ico,Fin.card_Ioo]
  omega

/-- Reversal of the k consecutive positions beginning at a, fixing the rest. -/
def Reversal (k : ℕ) (σ : Perm (Fin n)) : Prop :=
  ∃ a : ℕ, a + k ≤ n ∧ ∀ i : Fin n,
    (σ i).val = if a ≤ i.val ∧ i.val < a+k then a + (a+k-1-i.val) else i.val

lemma count (k : ℕ) (σ : Perm (Fin n)) (h : Reversal k σ) :
    r σ = k*(k-1)/2 := by
  obtain ⟨a,ha,rev⟩ := h
  have inv (x y : Fin n) : (⟨x,y⟩ : Pair n) ∈ inversions σ ↔
      y.val < x.val ∧ a ≤ y.val ∧ x.val < a+k := by
    rw [inv_mem,Fin.lt_def,Fin.lt_def,rev,rev]
    split_ifs <;> omega
  have sz : (finPairsLT k).card = k*(k-1)/2 := by
    simp only [finPairsLT,card_sigma,card_attachFin,card_range]
    exact (Fin.sum_univ_eq_sum_range (fun i => i) k).trans (sum_range_id k)
  rw [← sz,r,eq_comm]
  let shift (i : Fin k) : Fin n := ⟨a + i.val,by omega⟩
  apply card_bij (fun z _ => (⟨shift z.1,shift z.2⟩ : Pair n))
  · intro z hz
    rw [inv]
    rw [mem_finPairsLT] at hz
    simp only [shift]; omega
  · rintro ⟨i,j⟩ _ ⟨x,y⟩ _ e
    simp only [Sigma.mk.inj_iff,heq_eq_eq,shift,Fin.mk.injEq] at e ⊢
    exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
  · rintro ⟨x,y⟩ hxy
    rw [inv] at hxy
    let i : Fin k := ⟨x.val-a,by omega⟩
    let j : Fin k := ⟨y.val-a,by omega⟩
    refine ⟨⟨i,j⟩,mem_finPairsLT.mpr ?_,?_⟩
    · change j.val < i.val
      simp only [i,j]; omega
    · have h1 : shift i = x := Fin.ext (by simp only [shift,i]; omega)
      have h2 : shift j = y := Fin.ext (by simp only [shift,j]; omega)
      simp [h1,h2]

lemma criterion (k : ℕ) (σ : Perm (Fin n)) (h : Reversal k σ) :
    sign σ = 1 ↔ 4 ∣ k ∨ 4 ∣ (k-1) := by
  rw [sign_r,count k σ h,neg_one_pow_eq_one_iff_even (by decide : (-1:ℤˣ) ≠ 1),Nat.even_iff]
  have e := Nat.mul_mod k (k-1) 4
  have cases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases cases with a|a|a|a <;> rw [a] at e <;> omega

lemma four (l : List (Perm (Fin n))) (h : ∀ σ ∈ l, Reversal 4 σ) :
    ¬ l.prod.IsSwap := by
  have hz : sign l.prod = 1 := by
    induction l with
    | nil => simp
    | cons σ l ih =>
      rw [List.prod_cons,map_mul,(criterion 4 σ (h σ (by simp))).mpr (by decide),
        ih (fun τ ht => h τ (by simp [ht])),one_mul]
  intro hs
  exact (by decide : (-1 : ℤˣ) ≠ 1) (hs.sign_eq.symm.trans hz)

lemma three (l : List (Perm (Fin n))) (h : ∀ σ ∈ l, Reversal 3 σ)
    (i j : Fin n) (hj : j.val = i.val+1) : l.prod ≠ swap i j := by
  have preserve (x : Fin n) : (l.prod x).val % 2 = x.val % 2 := by
    induction l with
    | nil => rfl
    | cons σ l ih =>
      obtain ⟨a,ha,rev⟩ := h σ (by simp)
      rw [List.prod_cons,mul_apply,rev]
      specialize ih (fun τ ht => h τ (by simp [ht]))
      split_ifs <;> omega
  intro e
  have p := preserve i
  rw [e,swap_apply_left] at p
  omega

theorem reversals :
    (∀ n k (σ : Perm (Fin n)), Reversal k σ → r σ = k*(k-1)/2 ∧
      (sign σ = 1 ↔ 4 ∣ k ∨ 4 ∣ (k-1))) ∧
    (∀ n (l : List (Perm (Fin n))), (∀ σ ∈ l, Reversal 4 σ) → ¬ l.prod.IsSwap) ∧
    (∀ n (σ : Perm (Fin n)), Reversal 3 σ → sign σ = -1) ∧
    (∀ n (l : List (Perm (Fin n))), (∀ σ ∈ l, Reversal 3 σ) →
      ∀ i j : Fin n, j.val = i.val+1 → l.prod ≠ swap i j) :=
  ⟨fun _ k σ h => ⟨count k σ h,criterion k σ h⟩,@four,
   fun _ σ h => by rw [sign_r,count 3 σ h]; decide,@three⟩

end Arche.Lessons.Astra.ClaimsGrpPermutationsSign2.Pairs
