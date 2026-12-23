import Mathlib

namespace Arche.Lessons.MarkovChains.Shuffle

open Finset
variable {n k : ℕ}

-- Each order has one predecessor and insertion slot for a specified new card.
lemma insertUniform {A B : Type} [Fintype A] [Fintype B] [Nonempty A]
    (m : ℕ) (decode : B ≃ A × Fin (m+1)) (p : A → ℝ)
    (uniform : ∀ a, p a = 1 / Fintype.card A) (b : B) :
    p (decode b).1 / (m+1:ℝ) = 1 / Fintype.card B := by
  rw [uniform,Fintype.card_congr decode,Fintype.card_prod,Fintype.card_fin]
  push_cast
  simp [div_eq_mul_inv,mul_comm]

lemma mixture (q u tail rest : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hr : rest ∈ Set.Icc (0:ℝ) 1) (ht : 0 ≤ tail)
    (mix : q = (1-tail)*u + tail*rest) : |q-u| ≤ tail := by
  have e : q-u = tail*(rest-u) := by rw [mix]; ring
  rw [e,abs_mul,abs_of_nonneg ht]
  apply mul_le_of_le_one_right ht
  rw [abs_le]
  exact ⟨by linarith [hu.2,hr.1],by linarith [hu.1,hr.2]⟩

-- Conditional on the successive cards inserted below L, a final order
-- determines the preceding order and the latest insertion position.
def Code : ℕ → Type
  | 0 => Unit
  | m+1 => Code m × Fin (m+1)

noncomputable def codeMass : (m : ℕ) → Code m → ℝ
  | 0 => fun _ => 1
  | m+1 => fun w => codeMass m w.1 / ((m:ℝ)+1)

lemma uniformCode (m : ℕ) (w : Code m) : codeMass m w = 1 / m.factorial := by
  induction m with
  | zero => simp [codeMass]
  | succ m ih =>
    change Code m × Fin (m+1) at w
    simp only [codeMass,ih,Nat.factorial_succ]
    push_cast
    simp [div_eq_mul_inv,mul_comm]

-- A fixed subsequent sequence of moves permutes the deck orders.
abbrev Deck (n : ℕ) := Equiv.Perm (Fin n)

lemma afterStop (B : Finset (Deck n)) (decode : Deck n ≃ Code n)
    (later : Equiv.Perm (Deck n)) :
    ∑ d ∈ B, codeMass n (decode (later.symm d)) = (B.card : ℝ) / n.factorial := by
  simp [uniformCode,div_eq_mul_inv]

-- Group histories by all choices except the insertion slots below L and
-- the slot of L. Histories that have not stopped retain their actual orders.
lemma stoppedBound {H : Type} [Fintype H] (B : Finset (Deck n))
    (decode : H → Deck n ≃ Code n) (later : H → Equiv.Perm (Deck n))
    (mass : H → ℝ) (live : Deck n → ℝ) (nn : ∀ d, 0 ≤ live d)
    (norm : (∑ h, mass h) + ∑ d, live d = 1) (q : ℝ)
    (paths : q = (∑ h, mass h * ∑ d ∈ B, codeMass n (decode h ((later h).symm d))) +
      ∑ d ∈ B, live d) :
    |q - (B.card : ℝ) / n.factorial| ≤ ∑ d, live d := by
  let u := (B.card : ℝ) / n.factorial
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨by unfold u; positivity,?_⟩
    apply (div_le_one (by positivity : 0 < (n.factorial:ℝ))).mpr
    exact_mod_cast (show B.card ≤ n.factorial by
      simpa [Deck,Fintype.card_perm] using card_le_univ B)
  have le : ∑ d ∈ B, live d ≤ ∑ d, live d :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => nn d
  have low : 0 ≤ ∑ d ∈ B, live d := sum_nonneg fun d _ => nn d
  have ht := low.trans le
  have cond : ∃ r ∈ Set.Icc (0:ℝ) 1, (∑ d ∈ B, live d) = (∑ d, live d)*r := by
    rcases ht.eq_or_lt with z|pos
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by rw [mul_zero]; linarith⟩
    exact ⟨_,⟨div_nonneg low ht,(div_le_one pos).mpr le⟩,(mul_div_cancel₀ _ pos.ne').symm⟩
  obtain ⟨r,hr,rest⟩ := cond
  apply mixture q u _ r hu hr ht
  simp only [afterStop,← sum_mul] at paths
  rw [paths,rest,show 1 - ∑ d, live d = ∑ h, mass h by linarith]

-- Truncating each waiting time at the horizon loses no successful tuple.
noncomputable def complete (k : ℕ) (p : Fin n → ℝ) : ℝ :=
  ∑ w : Fin n → Fin (k+1), if (∑ i, (w i).val) ≤ k then
    ∏ i, (if (w i).val = 0 then 0 else (1-p i)^((w i).val-1)*p i) else 0

lemma reorder (p : Fin n → ℝ) (e : Equiv.Perm (Fin n)) :
    complete k (p ∘ e) = complete k p := by
  unfold complete
  let E : Equiv.Perm (Fin n → Fin (k+1)) :=
    ⟨fun w => w ∘ e.symm,fun w => w ∘ e,by intro w; ext; simp,by intro w; ext; simp⟩
  apply Fintype.sum_equiv E
  intro w
  have h : ∑ i, (E w i).val = ∑ i, (w i).val :=
    Equiv.sum_comp e.symm (fun i => (w i).val)
  rw [h]
  split
  · apply Fintype.prod_equiv e
    intro i
    simp [E]
  · rfl

abbrev Draws (n k : ℕ) := Fin k → Fin n
def missing (n k : ℕ) (i : Fin n) : Finset (Draws n k) :=
  univ.filter fun w => ∀ j, w j ≠ i

lemma countMissing (i : Fin n) : (missing n k i).card = (n-1)^k := by
  let E : ↥(missing n k i) ≃ (Fin k → {x : Fin n // x ≠ i}) :=
    { toFun := fun w j => ⟨w.val j,(mem_filter.mp w.property).2 j⟩
      invFun := fun w => ⟨fun j => (w j).val,mem_filter.mpr ⟨mem_univ _,fun j => (w j).property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_coe,Fintype.card_congr E,Fintype.card_fun,
    Fintype.card_subtype_compl (fun x => x = i)]
  simp

lemma couponBound (hn : 2 ≤ n) :
    ((univ.biUnion (missing n k)).card : ℝ) / (n:ℝ)^k ≤
      n * Real.exp (-(k:ℝ)/n) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have pos : (0:ℝ) < n := by linarith
  have count : (univ.biUnion (missing n k)).card ≤ n * (n-1)^k := by
    apply (card_biUnion_le).trans
    simp [countMissing]
  have one : ((n:ℝ)-1)/n ≤ Real.exp (-1/(n:ℝ)) := by
    convert Real.add_one_le_exp (-1/(n:ℝ)) using 1
    field_simp
    ring
  calc
    _ ≤ (n:ℝ)*((n:ℝ)-1)^k / (n:ℝ)^k := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [show (n:ℝ)-1 = ↑(n-1 : ℕ) by rw [Nat.cast_sub (by omega),Nat.cast_one]]
      exact_mod_cast count
    _ = n * (((n:ℝ)-1)/n)^k := by rw [div_pow,mul_div_assoc]
    _ ≤ n * Real.exp (-1/(n:ℝ))^k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by linarith) pos.le) one k) pos.le
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 2; ring

/-- prob.chains.shuffle.proof -/
theorem shuffle (hn : 2 ≤ n) (c : ℝ) (hk : (n:ℝ)*Real.log n + c*n ≤ k)
    {H : Type} [Fintype H] (B : Finset (Deck n))
    (decode : H → Deck n ≃ Code n) (later : H → Equiv.Perm (Deck n))
    (mass : H → ℝ) (live : Deck n → ℝ) (nn : ∀ d, 0 ≤ live d)
    (norm : (∑ h, mass h) + ∑ d, live d = 1) (q : ℝ)
    (paths : q = (∑ h, mass h * ∑ d ∈ B, codeMass n (decode h ((later h).symm d))) +
      ∑ d ∈ B, live d)
    (waits : 1-(∑ d, live d) = complete k (fun i : Fin n => ((i.val:ℝ)+1)/n))
    (coupons : 1 - ((univ.biUnion (missing n k)).card : ℝ) / (n:ℝ)^k =
      complete k (fun i : Fin n => ((n:ℝ)-i.val)/n)) :
    |q-(B.card:ℝ)/n.factorial| ≤ Real.exp (-c) := by
  let tail := ∑ d, live d
  have err : |q-(B.card:ℝ)/n.factorial| ≤ tail :=
    stoppedBound B decode later mass live nn norm q paths
  let p := fun i : Fin n => ((i.val:ℝ)+1)/n
  have rev : (fun i : Fin n => ((n:ℝ)-i.val)/n) = p ∘ Fin.revPerm := by
    funext i
    change _ = (((Fin.rev i).val:ℝ)+1)/n
    have e : (Fin.rev i).val + 1 + i.val = n := by simp [Fin.rev]; omega
    have eq : ((Fin.rev i).val:ℝ)+1+i.val = n := by exact_mod_cast e
    congr 1
    linarith
  rw [rev,reorder] at coupons
  change 1-tail = complete k p at waits
  have law : tail = ((univ.biUnion (missing n k)).card : ℝ) / (n:ℝ)^k := by linarith
  apply err.trans
  rw [law]
  apply (couponBound hn).trans
  have pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    _ ≤ n * Real.exp (-Real.log n - c) := by
      apply mul_le_mul_of_nonneg_left _ pos.le
      rw [Real.exp_le_exp,div_le_iff₀ pos]
      linarith
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log pos,← mul_assoc,
        mul_inv_cancel₀ pos.ne',one_mul]

end Arche.Lessons.MarkovChains.Shuffle
