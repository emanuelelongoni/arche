import Mathlib
import Arche.Lessons.FiniteChance.Entropy
noncomputable section
namespace Arche.Lessons.FiniteChance.SourceCoding
open Space Entropy Finset Real
open scoped Classical
variable {I : Type}
abbrev Word := List Bool
def words (n : ℕ) := univ.image (fun w : List.Vector Bool n => w.val)
lemma mem (v : Word) (n) : v ∈ words n ↔ v.length = n := by
  simp [words]
  exact ⟨by rintro ⟨w,rfl⟩; exact w.property, fun h => ⟨⟨v,h⟩,rfl⟩⟩
lemma count (n) : #(words n) = 2^n := by
  rw [words, card_image_of_injective (f := fun w : List.Vector Bool n => w.val) _ (fun a b e => Subtype.ext e), card_univ, card_vector]
  simp
def extWords (n : ℕ) (w : Word) := (words (n-w.length)).image (w ++ ·)
lemma starts {w v : Word} {n} (h : w.length ≤ n) :
    v ∈ extWords n w ↔ v.length = n ∧ w <+: v := by
  simp only [extWords, mem_image, mem]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨by simp; omega, u,rfl⟩
  · rintro ⟨a,u,rfl⟩
    simp at a
    exact ⟨u, by omega, rfl⟩

def code (s : Finset I) (l : I → ℕ) (w : I → Word) :=
  (∀ i ∈ s, (w i).length = l i) ∧ ∀ i ∈ s, ∀ j ∈ s, w i <+: w j → i = j

def cost (n : ℕ) := ((2:ℝ)^n)⁻¹
lemma blocked {s : Finset I} {l : I → ℕ} {w : I → Word} (c : code s l w)
    (n : ℕ) (h : ∀ i ∈ s, l i ≤ n) :
    (↑(#(s.biUnion fun i => extWords n (w i))) : ℝ) =
      (∑ i ∈ s, cost (l i)) * 2^n := by
  have a (i) (hi : i ∈ s) : (w i).length ≤ n := (c.1 i hi).trans_le (h i hi)
  have d : Set.PairwiseDisjoint (↑s) (fun i => extWords n (w i)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro v hv hv'
    rcases List.prefix_or_prefix_of_prefix ((starts (a i hi)).mp hv).2
      ((starts (a j hj)).mp hv').2 with e|e
    · exact ne (c.2 i hi j hj e)
    · exact ne (c.2 j hj i hi e).symm
  rw [card_biUnion d, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [extWords, card_image_of_injective _ (fun _ _ e => List.append_cancel_left e),
    count, c.1 i hi, Nat.cast_pow, Nat.cast_ofNat, cost, pow_sub₀ (2:ℝ) (by norm_num) (h i hi)]
  ring

lemma chooseCode (l : I → ℕ) (s : Finset I) (h : ∑ i ∈ s, cost (l i) ≤ 1) :
    ∃ w, code s l w := by
  induction s using Finset.induction_on_max_value l with
  | empty => exact ⟨fun _ => [], by simp [code]⟩
  | insert i s hi top ih =>
    rw [sum_insert hi] at h
    have a : ∑ j ∈ s, cost (l j) < 1 := by
      have : 0 < cost (l i) := by unfold cost; positivity
      linarith
    obtain ⟨w,c⟩ := ih a.le
    let B := s.biUnion fun j => extWords (l i) (w j)
    have small : #B < #(words (l i)) := by
      rw [count]
      have b := blocked c (l i) top
      have r : (#B : ℝ) < 2 ^ l i := b.trans_lt (by simpa using
        (mul_lt_mul_of_pos_right a (by positivity : (0:ℝ) < 2^l i)))
      exact_mod_cast r
    obtain ⟨v,hv,free⟩ := exists_mem_notMem_of_card_lt_card small
    have len := (mem _ _).mp hv
    have no (j) (hj : j ∈ s) (e : w j <+: v) : False :=
      free (mem_biUnion.mpr ⟨j,hj,(starts ((c.1 j hj).trans_le (top j hj))).mpr ⟨len,e⟩⟩)
    refine ⟨Function.update w i v, ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using len
      · simpa [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] using c.1 j hj
    intro j hj0 k hk0
    rcases mem_insert.mp hj0 with rfl|hj <;> rcases mem_insert.mp hk0 with rfl|hk
    · simp
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
      intro e
      have z := e.eq_of_length_le ((c.1 k hk).trans_le ((top k hk).trans_eq len.symm))
      exact (no k hk (by rw [z])).elim
    · rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact fun e => (no j hj e).elim
    · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
        Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
      exact c.2 _ hj _ hk

variable [Fintype I]
/-- prob.finite.source-coding.proof (a), by disjoint extensions and greedy choice. -/
theorem kraft (l : I → ℕ) : (∃ w, code univ l w) ↔ ∑ i, cost (l i) ≤ 1 := by
  refine ⟨?_,chooseCode l univ⟩
  rintro ⟨w,c⟩
  let n := univ.sup l
  have h (i) (hi : i ∈ univ) : l i ≤ n := le_sup hi
  have b : (univ.biUnion fun i => extWords n (w i)) ⊆ words n := by
    intro v hv
    obtain ⟨i,hi,e⟩ := mem_biUnion.mp hv
    exact (mem _ _).mpr ((starts ((c.1 i hi).trans_le (h i hi))).mp e).1
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
  rw [← blocked c n h, one_mul]
  have z := card_le_card b
  rw [count] at z
  exact_mod_cast z

lemma bits (n : ℕ) : info (cost n) = n := by
  rw [cost, info, log_inv, log_pow, neg_neg, mul_div_cancel_right₀ _ two.ne']

/-- prob.finite.source-coding.proof (b), lower bound and ceiling construction. -/
theorem coding (p : Law I) (hp : ∀ i, 0 < p.w i) :
    (∀ l w, code univ l w → E p (fun i => info (p.w i)) ≤ E p (fun i => l i)) ∧
    ∃ l w, code univ l w ∧ E p (fun i => l i) < E p (fun i => info (p.w i)) + 1 := by
  constructor
  · intro l w c
    have pos (i) : 0 < cost (l i) := by unfold cost; positivity
    simpa only [bits] using (gibbs p (fun i => cost (l i)) (fun i => (pos i).le)
      ((kraft l).mp ⟨w,c⟩) (fun i _ => pos i)).1
  let l i := ⌈info (p.w i)⌉₊
  have b (i) : cost (l i) ≤ p.w i := by
    have h : info (p.w i) ≤ info (cost (l i)) := by rw [bits]; exact Nat.le_ceil _
    rw [info, info, div_le_div_iff_of_pos_right two, neg_le_neg_iff] at h
    exact (log_le_log_iff (by unfold cost; positivity) (hp i)).mp h
  obtain ⟨w,c⟩ := (kraft l).mpr ((sum_le_sum fun i _ => b i).trans_eq p.total)
  refine ⟨l,w,c,?_⟩
  have ne : (univ : Finset I).Nonempty := by
    by_contra! h
    have t := p.total
    rw [h, sum_empty] at t
    norm_num at t
  rw [E, E, ← p.total, ← sum_add_distrib]
  apply sum_lt_sum_of_nonempty ne
  intro i hi
  have a : p.w i ≤ 1 := (single_le_sum (f := p.w) (fun j _ => p.pos j) hi).trans_eq p.total
  have u : 0 ≤ info (p.w i) := div_nonneg (neg_nonneg.mpr (log_nonpos (p.pos i) a)) two.le
  simpa [add_mul] using mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one u) (hp i)
end Arche.Lessons.FiniteChance.SourceCoding
