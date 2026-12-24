import Mathlib
import Arche.Lessons.Modular.PowerSums

namespace Arche.Lessons.Modular.SelectionsPrime
open Finset MvPolynomial PowerSums
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]

lemma flag (x : ZMod p) : x^(p-1) = if x ≠ 0 then 1 else 0 := by
  split
  · rename_i h; simpa [ZMod.card] using FiniteField.pow_card_sub_one_eq_one x h
  · rename_i h
    rw [not_ne_iff.mp h, zero_pow (Nat.sub_pos_of_lt hp.out.one_lt).ne']

abbrev Pos (p : ℕ) := Fin (2*p-1)

/-- nt.modular.egz-prime.proof-two-equations -/
theorem equations (a : Pos p → ℤ) :
    ∃ I : Finset (Pos p), I.card = p ∧ (p : ℤ) ∣ ∑ i ∈ I, a i := by
  have hp1 := hp.out.one_lt
  let f (b : Bool) : MvPolynomial (Pos p) (ZMod p) :=
    ∑ i, C (if b then (a i : ZMod p) else 1) * X i ^ (p-1)
  have hd (b : Bool) : (f b).totalDegree ≤ p-1 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X_pow, zero_add])
  have deg : ∑ b, (f b).totalDegree < Fintype.card (Pos p) := by
    apply lt_of_le_of_lt (sum_le_sum (fun b _ => hd b))
    simp [Pos]; omega
  obtain ⟨x, hx, he⟩ := chevalley f deg (by simp [f, zero_pow (show p-1 ≠ 0 by omega)])
  let I := univ.filter (fun i => x i ≠ 0)
  have hcard : (I.card : ZMod p) = 0 := by
    have hh := he false
    simp only [f, map_sum, map_mul, eval_C, eval_X, map_pow, flag, Bool.false_eq_true,
      ite_false, one_mul, ← sum_filter, sum_const, nsmul_one] at hh
    exact hh
  have hpos : 0 < I.card := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  have hle : I.card ≤ 2*p-1 := by simpa [Pos] using card_le_univ I
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hcard
  have eq : I.card = p := by
    obtain ⟨k,hk⟩ := hdiv
    rcases k with _|_|k
    · simp [hk] at hpos
    · simpa using hk
    · have hlt : I.card < 2*p := by omega
      nlinarith [Nat.zero_le (p*k)]
  refine ⟨I, eq, (CharP.intCast_eq_zero_iff (ZMod p) p _).mp ?_⟩
  have hh := he true
  simp only [f, map_sum, map_mul, eval_C, eval_X, map_pow, flag, ite_true, mul_ite,
    mul_zero, mul_one, ← sum_filter] at hh
  rw [Int.cast_sum]; exact hh

lemma multiplicity (J : Finset (Pos p)) (hj : 0 < J.card) (hu : J.card ≤ p-1) :
    p ∣ #((univ.powersetCard p).filter (J ⊆ ·)) := by
  have := hp.out.one_lt
  rw [card_filter_powersetCard_subset J univ p (subset_univ _) (by omega), card_univ,
    Fintype.card_fin]
  have h : p ∣ (2*p-1-J.card).factorial := hp.out.dvd_factorial.mpr (by omega)
  rw [← Nat.choose_mul_factorial_mul_factorial (show p-J.card ≤ 2*p-1-J.card by omega),
    hp.out.dvd_mul, hp.out.dvd_mul, hp.out.dvd_factorial, hp.out.dvd_factorial] at h
  exact (h.resolve_right (by omega)).resolve_right (by omega)

lemma sumPowers (a : Pos p → ℤ) :
    ∑ I ∈ (univ : Finset (Pos p)).powersetCard p, (∑ i ∈ I, (a i : ZMod p))^(p-1) = 0 := by
  have expansion (I : Finset (Pos p)) :
      (∑ i ∈ I, (a i : ZMod p))^(p-1) =
      ∑ t : Fin (p-1) → Pos p, if univ.image t ⊆ I then ∏ j, (a (t j) : ZMod p) else 0 := by
    rw [show ∑ i ∈ I, (a i : ZMod p) = ∑ i, if i ∈ I then (a i : ZMod p) else 0 by
      rw [← sum_filter]; simp, Fintype.sum_pow]
    apply sum_congr rfl
    intro t _
    rw [Fintype.prod_ite_zero]
    simp [image_subset_iff]
  simp_rw [expansion]
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  have hn : (univ.image t).Nonempty :=
    ⟨t ⟨0, Nat.sub_pos_of_lt hp.out.one_lt⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hm := multiplicity (univ.image t) (card_pos.mpr hn)
    (card_image_le.trans (by simp))
  rw [← sum_filter, sum_const, nsmul_eq_mul, (ZMod.natCast_eq_zero_iff _ _).mpr hm, zero_mul]

/-- nt.modular.egz-prime.proof-sum-over-all-selections -/
theorem countSelections (a : Pos p → ℤ) :
    let S := (univ : Finset (Pos p)).powersetCard p;
    #({I ∈ S | (p : ℤ) ∣ ∑ i ∈ I, a i}) ≡ 1 [MOD p] ∧
    ∃ I : Finset (Pos p), I.card = p ∧ (p : ℤ) ∣ ∑ i ∈ I, a i := by
  intro S
  let good (I : Finset (Pos p)) := (p : ℤ) ∣ ∑ i ∈ I, a i
  have ht := sumPowers a
  have fail : ((S.filter (fun I => ¬ good I)).card : ZMod p) = 0 := by
    simp only [good, ← CharP.intCast_eq_zero_iff (ZMod p) p, Int.cast_sum]
    simpa only [flag, ← sum_filter, sum_const, nsmul_one, ne_eq] using ht
  have hp1 := hp.out.one_lt
  have total : (S.card : ZMod p) = 1 := by
    have hl := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2*p-1) (k := p)
    have hdiv : (2*p-1)/p = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv, Nat.div_self hp.out.pos, Nat.mod_self, Nat.choose_zero_right,
      Nat.choose_self, one_mul] at hl
    unfold S
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hl
  have ok : ((S.filter good).card : ZMod p) = 1 := by
    rw [← card_filter_add_card_filter_not good, Nat.cast_add, fail, add_zero] at total
    exact total
  have hn : (S.filter good).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero] at ok
    exact zero_ne_one ok
  obtain ⟨I, hi⟩ := hn
  exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using ok),
    I, (mem_powersetCard.mp (mem_filter.mp hi).1).2, (mem_filter.mp hi).2⟩


lemma grow (B : Finset (ZMod p)) (hb : B.Nonempty) (hne : B ≠ univ)
    (d : ZMod p) (hd : d ≠ 0) : B.card < (B ∪ B.image (· + d)).card := by
  by_contra! h
  have eq := eq_of_subset_of_card_le subset_union_left h
  have step (x : ZMod p) (hx : x ∈ B) : x+d ∈ B := by
    rw [eq]; exact mem_union_right _ (mem_image_of_mem _ hx)
  obtain ⟨b,hb⟩ := hb
  have orbit (k : ℕ) : b + k*d ∈ B := by
    induction k with
    | zero => simpa
    | succ k ih => simpa [add_mul, add_assoc] using step _ ih
  apply hne
  apply eq_univ_of_forall
  intro x
  simpa [div_mul_cancel₀ _ hd] using orbit ((x-b)/d).val

lemma exchanges (d : Fin (p-1) → ZMod p) (hd : ∀ i, d i ≠ 0) (b t : ZMod p) :
    ∃ J : Finset (Fin (p-1)), b + ∑ j ∈ J, d j = t := by
  have reach (s : Finset (Fin (p-1))) : ∃ B : Finset (ZMod p), s.card+1 ≤ B.card ∧
      ∀ x ∈ B, ∃ J ⊆ s, b + ∑ j ∈ J, d j = x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨{b}, by simp, fun x hx => ⟨∅, by simp, by simp_all⟩⟩
    | @insert i s hi ih =>
      obtain ⟨B,hB,rep⟩ := ih
      refine ⟨B ∪ B.image (· + d i), ?_, ?_⟩
      · by_cases hall : B = univ
        · apply le_trans _ (card_le_card subset_union_left)
          rw [hall, card_univ, ZMod.card]
          have hle := card_le_univ (insert i s)
          rw [Fintype.card_fin] at hle
          have := hp.out.one_lt
          omega
        · rw [card_insert_of_notMem hi]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt hB (grow B (card_pos.mp (by omega))
            hall _ (hd i)))
      · intro x hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨J,hJ,hx⟩ := rep x hx
          exact ⟨J, hJ.trans (subset_insert _ _), hx⟩
        · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
          obtain ⟨J,hJ,rfl⟩ := rep y hy
          exact ⟨insert i J, insert_subset_insert i hJ, by
            rw [sum_insert (fun h => hi (hJ h))]; abel⟩
  obtain ⟨B,hB,rep⟩ := reach univ
  rw [card_univ, Fintype.card_fin] at hB
  have hall := eq_of_subset_of_card_le (subset_univ B) (by
    rw [card_univ, ZMod.card]; omega)
  obtain ⟨J,_,hJ⟩ := rep t (by rw [hall]; simp)
  exact ⟨J,hJ⟩

/-- nt.modular.egz-prime.proof-sort-and-exchange -/
theorem sortExchange (a : Pos p → ℤ) :
    ∃ I : Finset (Pos p), I.card = p ∧ (p : ℤ) ∣ ∑ i ∈ I, a i := by
  have := hp.out.one_lt
  let r (i : Pos p) := (a i : ZMod p).val
  let e := Tuple.sort r
  let b (i : Pos p) := (a (e i) : ZMod p)
  have mono : Monotone (fun i => (b i).val) := Tuple.monotone_sort r
  suffices ∃ I : Finset (Pos p), I.card = p ∧ ∑ i ∈ I, b i = 0 by
    obtain ⟨I,hI,hs⟩ := this
    refine ⟨I.image e, (card_image_of_injective _ e.injective).trans hI,
      (CharP.intCast_eq_zero_iff (ZMod p) p _).mp ?_⟩
    rw [Int.cast_sum, sum_image e.injective.injOn]; exact hs
  by_cases same : ∃ i j : Pos p, j.val = i.val + (p-1) ∧ b i = b j
  · obtain ⟨i,j,hij,he⟩ := same
    let u (k : Fin p) : Pos p := ⟨i.val + k.val, by omega⟩
    have hu : Function.Injective u := by
      intro k l h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
    have hc (k : Fin p) : b (u k) = b i := by
      have l := mono (show i ≤ u k from Fin.le_def.mpr (by simp [u]))
      have g := mono (show u k ≤ j from Fin.le_def.mpr (by simp only [u]; omega))
      change (b (u k)).val ≤ (b j).val at g
      rw [← he] at g
      exact ZMod.val_injective p (le_antisymm g l)
    refine ⟨univ.image u, by rw [card_image_of_injective _ hu]; simp, ?_⟩
    rw [sum_image hu.injOn]
    simp [hc, nsmul_eq_mul]
  let L (i : Fin (p-1)) : Pos p := ⟨i.val, by omega⟩
  let R (i : Fin (p-1)) : Pos p := ⟨i.val+(p-1), by omega⟩
  let z : Pos p := ⟨2*p-2, by omega⟩
  let d (i : Fin (p-1)) := b (R i) - b (L i)
  have hd (i) : d i ≠ 0 := sub_ne_zero.mpr (fun h => same ⟨L i,R i,rfl,h.symm⟩)
  obtain ⟨J,hJ⟩ := exchanges d hd (∑ i, b (L i)) (-b z)
  let u (i : Fin (p-1)) := if i ∈ J then R i else L i
  have hu : Function.Injective u := by
    intro i j h
    have eq := congrArg Fin.val h
    unfold u at eq
    split_ifs at eq <;> simp only [L,R] at eq <;> omega
  have hz : z ∉ univ.image u := by
    intro h
    obtain ⟨i,_,hi⟩ := mem_image.mp h
    have eq := congrArg Fin.val hi
    unfold u at eq
    split at eq <;> simp only [L,R,z] at eq <;> omega
  have hs : ∑ i, b (u i) = -b z := by
    rw [← hJ, show ∑ i ∈ J, d i = ∑ i, if i ∈ J then d i else 0 by rw [← sum_filter]; simp,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold u d
    split <;> abel
  refine ⟨insert z (univ.image u), ?_, ?_⟩
  · rw [card_insert_of_notMem hz, card_image_of_injective _ hu, card_univ, Fintype.card_fin]
    omega
  · rw [sum_insert hz, sum_image hu.injOn, hs, add_neg_cancel]

end Arche.Lessons.Modular.SelectionsPrime
