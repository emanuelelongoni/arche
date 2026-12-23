import Mathlib

namespace Arche.Lessons.CodesAndInformation.McMillan
open Finset Real
noncomputable section
-- Local copy of the cited construction from FiniteChance/SourceCoding.lean.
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

open Filter Topology
variable {A : Type} [Fintype A]

def joinWords (w : I → List A) (s : List I) := (s.map w).flatten

private lemma powerBound (w : I → List A) (ud : Function.Injective (joinWords w))
    (q : ℝ) (hq : q = Fintype.card A) (pos : 0 < q) (k : ℕ) (hk : 1 ≤ k) :
    (∑ i, (q⁻¹) ^ (w i).length)^k ≤ (k : ℝ) * (univ.sup fun i => (w i).length : ℕ) := by
  let L := univ.sup fun i => (w i).length
  let word (f : Fin k → I) := joinWords w (List.ofFn f)
  let len (f : Fin k → I) := (word f).length
  have lengthSum (f : Fin k → I) : len f = ∑ j, (w (f j)).length := by
    simp [len, word, joinWords, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  rw [Fintype.sum_pow]
  have expansion : (∑ f : Fin k → I, ∏ i, q⁻¹ ^ (w (f i)).length) =
      ∑ f : Fin k → I, q⁻¹ ^ len f := by
    apply sum_congr rfl
    intro f _
    rw [lengthSum, prod_pow_eq_pow_sum]
  rw [expansion]
  have inject : Function.Injective word := fun _ _ e => List.ofFn_injective (ud e)
  have nonempty (i : I) : 1 ≤ (w i).length := by
    by_contra! h
    have e : w i = [] := List.length_eq_zero_iff.mp (by omega)
    have bad : [i] = [] := ud (by simp [joinWords, e])
    contradiction
  have rangeLen : Set.MapsTo len (↑(univ : Finset (Fin k → I))) (↑(Icc 1 (k*L))) := by
    intro f _
    rw [mem_coe, mem_Icc, lengthSum]
    constructor
    · exact hk.trans (by simpa using sum_le_sum (s := univ) (fun j _ => nonempty (f j)))
    · simpa using sum_le_sum (s := univ) (fun j _ =>
        show (w (f j)).length ≤ L from le_sup (f := fun i => (w i).length) (mem_univ (f j)))
  rw [← sum_fiberwise_of_maps_to rangeLen]
  calc
    _ ≤ ∑ _m ∈ Icc 1 (k*L), (1 : ℝ) := by
      apply sum_le_sum
      intro m _
      let t := univ.filter fun f => len f = m
      let enc (f : ↥t) : List.Vector A m := ⟨word f, (mem_filter.mp f.property).2⟩
      have count' := Fintype.card_le_of_injective enc
        (fun _ _ h => Subtype.ext (inject (congrArg Subtype.val h)))
      rw [Fintype.card_coe, card_vector] at count'
      have bound : (#t : ℝ) ≤ q ^ m := by rw [hq]; exact_mod_cast count'
      change ∑ f ∈ t, q⁻¹ ^ len f ≤ 1
      rw [sum_congr rfl (g := fun _ => q⁻¹ ^ m)
        (fun f hf => by rw [(mem_filter.mp hf).2]), sum_const, nsmul_eq_mul, inv_pow,
        ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
      exact bound
    _ = _ := by simp [Nat.card_Icc, L]

/-- prob.codes.mcmillan.proof. Karush's power bound and the binary prefix realization. -/
theorem mcmillan (w : I → List A) (ud : Function.Injective (joinWords w))
    (hq : 2 ≤ Fintype.card A) :
    (∑ i, ((Fintype.card A : ℝ)⁻¹) ^ (w i).length) ≤ 1 ∧
    (Fintype.card A = 2 → ∃ v, code univ (fun i => (w i).length) v) := by
  let q : ℝ := Fintype.card A
  let L : ℝ := ↑(univ.sup fun i => (w i).length)
  let s := ∑ i, q⁻¹ ^ (w i).length
  have pos : 0 < q := by unfold q; exact_mod_cast (by omega : 0 < Fintype.card A)
  have bound : s ≤ 1 := by
    by_contra! h
    have lim := (tendsto_pow_const_div_const_pow_of_one_lt 1 h).mul_const L
    rw [zero_mul] at lim
    obtain ⟨k, hk, small⟩ := ((eventually_ge_atTop 1).and
      (lim.eventually (gt_mem_nhds zero_lt_one))).exists
    change (k : ℝ)^1 / s^k * L < 1 at small
    rw [pow_one, div_mul_eq_mul_div, div_lt_iff₀ (by positivity), one_mul] at small
    exact small.not_ge (powerBound w ud q rfl pos k hk)
  refine ⟨bound, fun two => chooseCode _ _ ?_⟩
  unfold s q at bound
  simpa [two, cost, inv_pow] using bound
end
end Arche.Lessons.CodesAndInformation.McMillan
