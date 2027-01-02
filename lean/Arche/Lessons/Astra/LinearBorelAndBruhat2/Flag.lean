import Arche.Lessons.Astra.LinearBorelAndBruhat1.Flags

namespace Arche.Lessons.Astra.LinearBorelAndBruhat2.Flag
open Arche.Lessons.Catalogue.Sylow Arche.Lessons.Catalogue.Sylow.SharedS08Flags
open Module
noncomputable section
variable {F : Type*} [Field F] {n k : ℕ}

abbrev Next (A : Submodule F (Fin n → F)) :=
  {B : Submodule F (Fin n → F) // A ≤ B ∧ finrank F B = finrank F A + 1}

/-- Every outside vector identifies exactly one extension, namely its span with A. -/
def outside (A : Submodule F (Fin n → F)) :
    (Σ B : Next A, ↥((B.val : Set (Fin n → F)) \ (A : Set (Fin n → F)))) ≃
      ↥((A : Set (Fin n → F))ᶜ) where
  toFun t := ⟨t.2.val,t.2.property.2⟩
  invFun v := ⟨⟨A ⊔ Submodule.span F {v.val},le_sup_left,
    Submodule.finrank_sup_span_singleton (show v.val ∉ A from v.2)⟩,
    ⟨v.val,Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v.val)),v.2⟩⟩
  right_inv _ := rfl
  left_inv := by
    rintro ⟨⟨B,hA,hd⟩,⟨v,hv,ha⟩⟩
    change v ∈ B at hv
    change v ∉ A at ha
    have e : A ⊔ Submodule.span F {v} = B := by
      refine Submodule.eq_of_le_of_finrank_eq (sup_le hA ((Submodule.span_singleton_le_iff_mem v B).mpr hv)) ?_
      rw [Submodule.finrank_sup_span_singleton ha,hd]
    subst B
    rfl

variable [Finite F]

lemma choices (A : Submodule F (Fin n → F)) (hA : finrank F A = k) (hk : k < n) :
    Nat.card (Next A) = (Nat.card F ^ (n-k) - 1) / (Nat.card F - 1) := by
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have powA : (A : Set (Fin n → F)).ncard = q ^ k := by
    change Nat.card A = _
    rw [Module.natCard_eq_pow_finrank (K := F),hA]
  have powB (B : Next A) :
      Nat.card ↥((B.val : Set (Fin n → F)) \ (A : Set (Fin n → F))) = q^(k+1) - q^k := by
    rw [Nat.card_coe_set_eq,Set.ncard_sdiff (show (A : Set (Fin n → F)) ⊆ (B.val : Set (Fin n → F)) from B.2.1),powA]
    change Nat.card B.val - _ = _
    rw [Module.natCard_eq_pow_finrank (K := F),B.2.2,hA]
  let _ := Fintype.ofFinite (Next A)
  have h := Nat.card_congr (outside A)
  rw [Nat.card_sigma, Finset.sum_congr rfl fun B _ => powB B,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq,Set.ncard_compl, powA, show Nat.card (Fin n → F) = q^n by
        rw [Module.natCard_eq_pow_finrank (K := F), finrank_fin_fun]] at h
  have hz : 0 < q^k := pow_pos (by omega) _
  have e : Nat.card (Next A) * (q - 1) = q^(n-k) - 1 := by
    apply Nat.eq_of_mul_eq_mul_right hz
    rw [mul_assoc, Nat.sub_mul, Nat.sub_mul, one_mul, ← pow_succ', ← pow_add,
      Nat.sub_add_cancel hk.le]
    exact h
  change Nat.card (Next A) = (q ^ (n-k) - 1) / (q - 1)
  rw [← e,Nat.mul_div_cancel _ (by omega)]

abbrev Chain (F : Type*) [Field F] (n k : ℕ) := CompleteFlag F (Fin n → F) k

def append (W : Chain F n k) (B : Next (W.space (Fin.last k))) : Chain F n (k+1) where
  space := Fin.snoc W.space B.val
  mono := by
    intro i j h
    cases j using Fin.lastCases
    · cases i using Fin.lastCases
      · exact le_rfl
      · simpa using (W.mono (Fin.le_last _)).trans B.2.1
    · cases i using Fin.lastCases
      · exact False.elim ((Fin.castSucc_lt_last _).not_ge h)
      · simpa using W.mono (Fin.castSucc_le_castSucc_iff.mp h)
  finrank_space := by
    intro j
    cases j using Fin.lastCases
    · rw [Fin.snoc_last,B.2.2,W.finrank_space]; rfl
    · rw [Fin.snoc_castSucc,W.finrank_space]; rfl

def truncate (W : Chain F n (k+1)) : Chain F n k where
  space i := W.space i.castSucc
  mono _ _ h := W.mono (Fin.castSucc_le_castSucc_iff.mpr h)
  finrank_space i := W.finrank_space i.castSucc

omit [Finite F] in
lemma pair_eq {W W' : Chain F n k} {B : Next (W.space (Fin.last k))} {B' : Next (W'.space (Fin.last k))} (e : W = W') (h : B.val = B'.val) : HEq B B' := by
  subst W'; exact heq_of_eq (Subtype.ext h)

def extend : (Σ W : Chain F n k, Next (W.space (Fin.last k))) ≃ Chain F n (k+1) where
  toFun t := append t.1 t.2
  invFun W := ⟨truncate W, ⟨W.space (Fin.last _), W.mono (Fin.le_last _),
    by simp [W.finrank_space,(truncate W).finrank_space]⟩⟩
  right_inv W := by
    apply CompleteFlag.ext
    funext i
    cases i using Fin.lastCases <;> simp [append,truncate]
  left_inv := by
    rintro ⟨W,B⟩
    apply Sigma.ext (show truncate (append W B) = W from
      CompleteFlag.ext (funext fun i => by simp [truncate,append]))
    apply pair_eq (CompleteFlag.ext (funext fun i => by simp [truncate,append]))
    simp [append]

lemma partial_count (hk : k ≤ n) :
    Nat.card (Chain F n k) =
      ∏ i ∈ Finset.range k, (Nat.card F ^ (n-i) - 1) / (Nat.card F - 1) := by
  induction k with
  | zero =>
    rw [Finset.prod_range_zero, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun W W' => CompleteFlag.ext (funext fun j => ?_)⟩, ⟨GeneralLinearByFlags.zeroFlag⟩⟩
    rw [Fin.fin_one_eq_zero j,GeneralLinearByFlags.space_zero,GeneralLinearByFlags.space_zero]
  | succ k ih =>
    let _ := Fintype.ofFinite (Chain F n k)
    have step (W : Chain F n k) := choices (W.space (Fin.last k)) (W.finrank_space _) (show k < n from hk)
    rw [← Nat.card_congr (extend (F := F) (n := n) (k := k)), Nat.card_sigma,
      Finset.sum_congr rfl fun W _ => step W, Finset.sum_const, Finset.card_univ,
      smul_eq_mul, ← Nat.card_eq_fintype_card, ih (by omega), Finset.prod_range_succ]
    rfl

theorem certificate (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (∀ k < n, ∀ A : Submodule F (Fin n → F), finrank F A = k →
      Nat.card (Next A) = (Nat.card F ^ (n-k) - 1) / (Nat.card F - 1)) ∧
    Nat.card (Chain F n n) = (∏ i ∈ Finset.range n, (Nat.card F ^ (i+1) - 1) / (Nat.card F - 1)) ∧
    Nat.card (Chain F n n) = ∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i+1), Nat.card F ^ j := by
  have count : Nat.card (Chain F n n) =
      ∏ i ∈ Finset.range n, (Nat.card F ^ (i+1) - 1) / (Nat.card F - 1) := by
    rw [partial_count le_rfl, ← Finset.prod_range_reflect
      (fun i => (Nat.card F ^ (i+1) - 1) / (Nat.card F - 1)) n]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [show n - 1 - i + 1 = n-i by have := Finset.mem_range.mp hi; omega]
  exact ⟨fun _ hk A hA => choices A hA hk, count,
    count.trans (Finset.prod_congr rfl fun i _ => quotient_eq_sum i)⟩

end
end Arche.Lessons.Astra.LinearBorelAndBruhat2.Flag
