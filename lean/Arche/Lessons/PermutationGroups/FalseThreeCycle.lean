import Arche.Lessons.PermutationGroups.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! A transitive group with a 3-cycle that does not contain the alternating group. -/

namespace Arche.Lessons.PermutationGroups.FalseThreeCycle

open MulAction Equiv Equiv.Perm

/-- The points `1, …, 6` of the text are `0, …, 5`. Here `a = (1 2 3)`. -/
def a : Perm (Fin 6) := swap 0 1 * swap 1 2
/-- `b = (4 5 6)`. -/
def b : Perm (Fin 6) := swap 3 4 * swap 4 5
/-- `t = (1 4)(2 5)(3 6)`. -/
def t : Perm (Fin 6) := swap 0 3 * swap 1 4 * swap 2 5

def G : Subgroup (Perm (Fin 6)) := Subgroup.closure {a, b, t}

lemma a_mem : a ∈ G := Subgroup.subset_closure (by simp)
lemma b_mem : b ∈ G := Subgroup.subset_closure (by simp)
lemma t_mem : t ∈ G := Subgroup.subset_closure (by simp)

lemma relations : t * a * t⁻¹ = b ∧ t * b * t⁻¹ = a ∧ a * b = b * a ∧
    a ^ 3 = 1 ∧ b ^ 3 = 1 ∧ t ^ 2 = 1 := by decide

/-- The word `a ^ i b ^ j t ^ k`. -/
def word (q : Fin 3 × Fin 3 × Fin 2) : Perm (Fin 6) := a ^ (q.1 : ℕ) * b ^ (q.2.1 : ℕ) * t ^ (q.2.2 : ℕ)

lemma word_injective : Function.Injective word := by decide +kernel

/-- Multiplication by a generator permutes the words, by the relations. -/
lemma step (q : Fin 3 × Fin 3 × Fin 2) :
    (∃ r, a * word q = word r) ∧ (∃ r, b * word q = word r) ∧ ∃ r, t * word q = word r := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := relations
  obtain ⟨i, j, k⟩ := q
  have ta : t * a = b * t := by rw [← h1]; group
  have tb : t * b = a * t := by rw [← h2]; group
  have red : ∀ (x : Perm (Fin 6)) (n : ℕ), 0 < n → x ^ n = 1 → ∀ l, x ^ (l % n) = x ^ l :=
    fun x n _ h l => by
      conv_rhs => rw [← Nat.mod_add_div l n, pow_add, pow_mul, h, one_pow, mul_one]
  refine ⟨⟨(i + 1, j, k), ?_⟩, ⟨(i, j + 1, k), ?_⟩, ⟨(j, i, k + 1), ?_⟩⟩
  · simp only [word, Fin.val_add, Fin.val_one, red a 3 (by norm_num) h4]
    rw [pow_succ']; simp only [mul_assoc]
  · simp only [word, Fin.val_add, Fin.val_one, red b 3 (by norm_num) h5]
    have hc : b * a ^ (i : ℕ) = a ^ (i : ℕ) * b := ((Commute.pow_left h3 _).eq).symm
    rw [pow_succ', ← mul_assoc, ← mul_assoc, hc]; simp only [mul_assoc]
  · simp only [word, Fin.val_add, Fin.val_one, red t 2 (by norm_num) h6]
    have ha : t * a ^ (i : ℕ) = b ^ (i : ℕ) * t := (SemiconjBy.pow_right ta _).eq
    have hb : t * b ^ (j : ℕ) = a ^ (j : ℕ) * t := (SemiconjBy.pow_right tb _).eq
    have hab : b ^ (i : ℕ) * a ^ (j : ℕ) = a ^ (j : ℕ) * b ^ (i : ℕ) :=
      ((Commute.pow_pow h3 _ _).eq).symm
    calc t * (a ^ (i : ℕ) * b ^ (j : ℕ) * t ^ (k : ℕ))
        = t * a ^ (i : ℕ) * b ^ (j : ℕ) * t ^ (k : ℕ) := by simp only [mul_assoc]
      _ = b ^ (i : ℕ) * (t * b ^ (j : ℕ)) * t ^ (k : ℕ) := by rw [ha]; simp only [mul_assoc]
      _ = b ^ (i : ℕ) * a ^ (j : ℕ) * (t * t ^ (k : ℕ)) := by rw [hb]; simp only [mul_assoc]
      _ = _ := by rw [hab, ← pow_succ']

/-- Every element of `G` is one of the words. -/
lemma mem_iff (g : Perm (Fin 6)) : g ∈ G ↔ ∃ q, g = word q := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction_left with
    | one => exact ⟨(0, 0, 0), by simp [word]⟩
    | mul_left x hx y _ ih =>
      obtain ⟨q, rfl⟩ := ih
      rcases hx with rfl | rfl | rfl
      · exact (step q).1
      · exact (step q).2.1
      · exact (step q).2.2
    | inv_mul_cancel x hx y _ ih =>
      obtain ⟨q, rfl⟩ := ih
      obtain ⟨-, -, -, h4, h5, h6⟩ := relations
      -- the inverse of a generator is a power of it
      rcases hx with rfl | rfl | rfl
      · obtain ⟨r, hr⟩ := (step q).1
        obtain ⟨r', hr'⟩ := (step r).1
        exact ⟨r', by rw [← hr', ← hr, ← mul_assoc, inv_eq_of_mul_eq_one_left (a := a * a)
          (by rw [← h4]; rfl)]⟩
      · obtain ⟨r, hr⟩ := (step q).2.1
        obtain ⟨r', hr'⟩ := (step r).2.1
        exact ⟨r', by rw [← hr', ← hr, ← mul_assoc, inv_eq_of_mul_eq_one_left (a := b * b)
          (by rw [← h5]; rfl)]⟩
      · obtain ⟨r, hr⟩ := (step q).2.2
        exact ⟨r, by rw [← hr, inv_eq_of_mul_eq_one_left (a := t) (by rw [← h6]; rfl)]⟩
  · rintro ⟨q, rfl⟩
    exact G.mul_mem (G.mul_mem (G.pow_mem a_mem _) (G.pow_mem b_mem _)) (G.pow_mem t_mem _)

lemma card_G : Nat.card G = 18 := by
  have : (G : Set (Perm (Fin 6))) = Set.range word := by
    ext g; exact (mem_iff g).trans ⟨fun ⟨q, h⟩ => ⟨q, h.symm⟩, fun ⟨q, h⟩ => ⟨q, h.symm⟩⟩
  have h2 : Nat.card G = Nat.card (Set.range word) := congrArg (fun S : Set _ => Nat.card S) this
  rw [h2, ← Nat.card_congr (Equiv.ofInjective word word_injective)]
  simp

lemma transitive : IsPretransitive G (Fin 6) := by
  -- every point is the image of the first point under one of the words
  have key : ∀ x : Fin 6, ∃ q, word q 0 = x := by decide +kernel
  rw [isPretransitive_iff_base (0 : Fin 6)]
  intro x
  obtain ⟨q, hq⟩ := key x
  exact ⟨⟨word q, (mem_iff _).2 ⟨q, rfl⟩⟩, hq⟩

/-- The two triangles form an invariant partition: `{1, 2, 3}` is a block of `G`. -/
lemma block : IsBlock G ({0, 1, 2} : Set (Fin 6)) := by
  have key : ∀ q, (∀ x : Fin 6, (x : ℕ) < 3 → (word q x : ℕ) < 3) ∨
      ∀ x : Fin 6, (x : ℕ) < 3 → ¬ (word q x : ℕ) < 3 := by decide +kernel
  have hB : ∀ x : Fin 6, x ∈ ({0, 1, 2} : Set (Fin 6)) ↔ (x : ℕ) < 3 := by
    intro x; fin_cases x <;> simp
  rw [isBlock_iff_smul_eq_or_disjoint]
  rintro ⟨g, hg⟩
  obtain ⟨q, rfl⟩ := (mem_iff g).1 hg
  rcases key q with h | h
  · left
    refine Set.eq_of_subset_of_ncard_le ?_ (by rw [Set.ncard_smul_set]) (Set.toFinite _)
    rintro _ ⟨x, hx, rfl⟩
    exact (hB _).2 (h x ((hB x).1 hx))
  · right
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ h'
    exact h x ((hB x).1 hx) ((hB _).1 h')

/-- grp.permutation-groups.false-three-cycle.witness. The group `G ≤ S₆` generated by `(1 2 3)`,
`(4 5 6)` and `(1 4)(2 5)(3 6)` is transitive of order 18 and contains a 3-cycle, but not `A₆`,
which has order 360. It is not primitive: the first triangle is a block. So the claim that a
transitive group with a 3-cycle contains the alternating group is false. -/
theorem witness :
    (IsPretransitive G (Fin 6) ∧ (∃ σ ∈ G, σ.IsThreeCycle) ∧ Nat.card G = 18 ∧
      Nat.card (alternatingGroup (Fin 6)) = 360 ∧ ¬ alternatingGroup (Fin 6) ≤ G ∧
      IsBlock G ({0, 1, 2} : Set (Fin 6))) ∧
    ¬ ∀ (X : Type) [Fintype X] [DecidableEq X] (H : Subgroup (Perm X)), IsPretransitive H X →
      (∃ σ ∈ H, σ.IsThreeCycle) → alternatingGroup X ≤ H := by
  have three : ∃ σ ∈ G, σ.IsThreeCycle := ⟨a, a_mem, by
    rw [a, swap_comm 0 1]
    exact isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)⟩
  have order : Nat.card (alternatingGroup (Fin 6)) = 360 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have not_le : ¬ alternatingGroup (Fin 6) ≤ G := fun h => by
    have := Subgroup.card_le_of_le h
    rw [order, card_G] at this
    omega
  exact ⟨⟨transitive, three, card_G, order, not_le, block⟩, fun h => not_le (h _ G transitive three)⟩

end Arche.Lessons.PermutationGroups.FalseThreeCycle
