import Arche.Lessons.Astra.GrpLettersBoxesAndNails1.Rules

namespace Arche.Lessons.Astra.GrpLettersBoxesAndNails1.Long

variable {n : ℕ}

abbrev Middle (n : ℕ) := {A : Finset (Fin n) // A.card = n / 2}

def family (T : Set (Middle n)) : Set (Finset (Fin n)) :=
  {A | n / 2 < A.card ∨ ∃ x ∈ T, x.val = A}

lemma good (hn : 2 ≤ n) (T : Set (Middle n)) : Good (family T) := by
  refine ⟨?_, Or.inl ?_, ?_⟩
  · rintro (h | ⟨x, _, hx⟩)
    · simp at h
    · have h := x.property
      rw [hx, Finset.card_empty] at h
      omega
  · rw [Finset.card_univ, Fintype.card_fin]
    omega
  · rintro A (h | ⟨x, hx, rfl⟩) B hAB
    · exact Or.inl (lt_of_lt_of_le h (Finset.card_le_card hAB))
    · by_cases h : B ⊆ x.val
      · exact Or.inr ⟨x, hx, Finset.Subset.antisymm hAB h⟩
      · exact Or.inl (x.property ▸ Finset.card_lt_card ⟨hAB, h⟩)

lemma distinct : Function.Injective (family (n := n)) := by
  have iff_mem (T : Set (Middle n)) (x : Middle n) : x.val ∈ family T ↔ x ∈ T := by
    constructor
    · rintro (h | ⟨y, hy, he⟩)
      · exact (ne_of_lt h x.property.symm).elim
      · exact Subtype.ext he ▸ hy
    · exact fun h => Or.inr ⟨x, h, rfl⟩
  intro T U h
  ext x
  rw [← iff_mem, ← iff_mem U, h]

def pad (L : ℕ) (w : List (Fin n × Bool)) (i : Fin L) : Option (Fin n × Bool) :=
  w[i.val]?

lemma unpad {L : ℕ} {w v : List (Fin n × Bool)} (hw : w.length ≤ L)
    (hv : v.length ≤ L) (h : pad L w = pad L v) : w = v := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · exact congrFun h ⟨i, hi⟩
  · rw [List.getElem?_eq_none (hw.trans (le_of_not_gt hi)),
        List.getElem?_eq_none (hv.trans (le_of_not_gt hi))]

lemma compare_lengths (hn : 2 ≤ n) {L : ℕ}
    (h : 2 ^ (n.choose (n / 2)) ≤ (2*n+1)^L) :
    (n.choose (n / 2) : ℝ) / Real.logb 2 (2*n+1) ≤ L := by
  have hp : (1 : ℝ) < 2*n+1 := by exact_mod_cast (show 1 < 2*n+1 by omega)
  apply (div_le_iff₀ (Real.logb_pos (by norm_num) hp)).2
  have hr : (2 : ℝ) ^ (n.choose (n / 2)) ≤ (2*n+1)^L := by exact_mod_cast h
  have ht := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hr
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at ht

theorem longCords (hn : 2 ≤ n)
    (existsWord : ∀ F : Set (Finset (Fin n)), Good F → ∃ w, fall w = F) :
    ∃ F : Set (Finset (Fin n)), Good F ∧
      (∀ w : List (Fin n × Bool), fall (FreeGroup.mk w) = F →
        (n.choose (n / 2) : ℝ) / Real.logb 2 (2*n+1) ≤ w.length) ∧
      ∀ g : FreeGroup (Fin n), fall g = F →
        (n.choose (n / 2) : ℝ) / Real.logb 2 (2*n+1) ≤ g.toWord.length := by
  classical
  have avail (T : Set (Middle n)) : ∃ k : ℕ, ∃ w : List (Fin n × Bool),
      w.length = k ∧ fall (FreeGroup.mk w) = family T := by
    obtain ⟨g, hg⟩ := existsWord _ (good hn T)
    exact ⟨_, g.toWord, rfl, by rwa [FreeGroup.mk_toWord]⟩
  choose w len hw using fun T => Nat.find_spec (avail T)
  obtain ⟨T, _, hT⟩ := Finset.univ.exists_max_image
    (fun U => (w U).length) Finset.univ_nonempty
  let L := (w T).length
  have short (U) : (w U).length ≤ L := hT U (Finset.mem_univ U)
  have hinj : Function.Injective (fun U => pad L (w U)) := by
    intro U V he
    apply distinct
    rw [← hw U, ← hw V, unpad (short U) (short V) he]
  have count := Fintype.card_le_of_injective _ hinj
  simp only [Middle, Fintype.card_set, Fintype.card_finset_len, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_bool] at count
  rw [Nat.mul_comm n 2] at count
  have bound (v : List (Fin n × Bool)) (hv : fall (FreeGroup.mk v) = family T) :
      (n.choose (n / 2) : ℝ) / Real.logb 2 (2*n+1) ≤ v.length := by
    apply (compare_lengths hn count).trans
    apply Nat.cast_le.mpr
    change (w T).length ≤ _
    rw [len T]
    exact Nat.find_min' (avail T) ⟨v, rfl, hv⟩
  exact ⟨_, good hn T, bound, fun g hg => bound g.toWord (by rwa [FreeGroup.mk_toWord])⟩

theorem forty :
    (2 : ℝ) * 10^10 < (Nat.choose 40 20 : ℝ) / Real.logb 2 (2*40+1) := by
  have hc : Nat.choose 40 20 = 137846528820 := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 20 ≤ 40 by decide)
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos 20)
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (40 - 20))
    rw [h]
    decide
  have hl : Real.logb 2 81 < 6.4 := by
    have h := Real.logb_lt_logb (b := 2) (x := (81 : ℝ)^5) (y := 2^32)
      (by norm_num) (by positivity) (by norm_num)
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h
    norm_num at h
    linarith
  rw [hc, show (2 : ℝ)*40+1 = 81 by norm_num]
  apply (lt_div_iff₀ (Real.logb_pos (by norm_num) (by norm_num))).2
  push_cast
  linarith


theorem certificate :
    (∀ n : ℕ, 2 ≤ n → ∃ F : Set (Finset (Fin n)), Good F ∧
      (∀ w : List (Fin n × Bool), fall (FreeGroup.mk w) = F →
        (n.choose (n / 2) : ℝ) / Real.logb 2 (2*n+1) ≤ w.length) ∧
      ∀ g : FreeGroup (Fin n), fall g = F →
        (n.choose (n / 2) : ℝ) / Real.logb 2 (2*n+1) ≤ g.toWord.length) ∧
    (2 : ℝ) * 10^10 < (Nat.choose 40 20 : ℝ) / Real.logb 2 (2*40+1) :=
  ⟨fun _ hn => longCords hn Rules.realize, forty⟩

end Arche.Lessons.Astra.GrpLettersBoxesAndNails1.Long

