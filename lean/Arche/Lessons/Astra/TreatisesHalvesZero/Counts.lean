import Arche.Lessons.Astra.TreatisesHalvesZero.Shared


namespace Arche.Lessons.Astra.TreatisesHalvesZero.Counts

open Shared Finset
variable {α : Type*} [DecidableEq α] (S : Surface α)

lemma valSum : (∑ v ∈ S.V, S.valence v) = 3*S.F.card := by
  have e := S.exchange (fun _ _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at e
  rw [sum_congr (s₁ := S.F) rfl S.tri, sum_const, smul_eq_mul,mul_comm] at e
  exact e

theorem halves_six :
    (∑ v ∈ S.V, (6 - (S.valence v : ℤ))) = 6*S.chi ∧
    (S.chi = 2 →
      ((∀ v ∈ S.V, S.valence v = 5 ∨ S.valence v = 6) →
        (S.V.filter fun v => S.valence v = 5).card = 12) ∧
      ∀ n : ℕ, 3 ≤ n → (∀ v ∈ S.V, S.valence v = n) →
        (n = 3 ∧ S.V.card = 4) ∨ (n = 4 ∧ S.V.card = 6) ∨ (n = 5 ∧ S.V.card = 12)) := by
  have e : (∑ v ∈ S.V, (6 - (S.valence v : ℤ))) = 6*S.chi := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,valSum]
    push_cast
    linarith [S.twiceChi]
  refine ⟨e,fun h => ?_⟩
  rw [h] at e
  constructor
  · intro hn
    rw [sum_congr rfl (g := fun v => if S.valence v = 5 then (1:ℤ) else 0)
      (fun v hv => by rcases hn v hv with a|a <;> norm_num [a]), ← sum_filter,
      sum_const,nsmul_eq_mul,mul_one] at e
    omega
  · intro n hn hv
    rw [sum_congr rfl (g := fun _ => 6 - (n:ℤ)) (fun v h => by rw [hv v h]),
      sum_const,nsmul_eq_mul] at e
    have hl : n < 6 := by
      by_contra! h'
      have := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg S.V.card)
        (show 6 - (n:ℤ) ≤ 0 by omega)
      omega
    interval_cases n <;> omega

theorem halves_handle :
    (∀ {β : Type*} [DecidableEq β] (T : Surface β),
      T.V.card + 3 = S.V.card → T.F.card + 2 = S.F.card → T.chi = S.chi - 2) ∧
    (∀ (g : ℕ) (v f : ℕ → ℕ), v 0 = S.V.card → f 0 = S.F.card → S.chi = 2 →
      (∀ i < g, v (i+1) + 3 = v i ∧ f (i+1) + 2 = f i) →
      2 * (v g : ℤ) - f g = 2 * (2 - 2 * (g:ℤ))) := by
  have h := S.twiceChi
  constructor
  · intro β _ T hv hf
    have := T.twiceChi
    omega
  · intro g v f hv hf hc steps
    induction g with
    | zero => omega
    | succ g ih =>
      have := ih (fun i hi => steps i (by omega))
      obtain ⟨_,_⟩ := steps g (by omega)
      omega

theorem halves_wind (A : Finset (α × Finset α)) (B : Finset (Finset α × Finset α))
    (ha : ∀ p ∈ A, p.1 ∈ S.V ∧ p.2 ∈ S.E ∧ p.1 ∈ p.2)
    (hb : ∀ p ∈ B, p.1 ∈ S.E ∧ p.2 ∈ S.F ∧ p.1 ⊆ p.2)
    (av : Set.InjOn Prod.fst (A : Set (α × Finset α))) (ae : Set.InjOn Prod.snd (A : Set (α × Finset α)))
    (be : Set.InjOn Prod.fst (B : Set (Finset α × Finset α))) (bf : Set.InjOn Prod.snd (B : Set (Finset α × Finset α)))
    (hd : Disjoint (A.image Prod.snd) (B.image Prod.fst)) :
    ((S.V \ A.image Prod.fst).card : ℤ) -
      (S.E \ (A.image Prod.snd ∪ B.image Prod.fst)).card +
      (S.F \ B.image Prod.snd).card = S.chi := by
  have va : A.image Prod.fst ⊆ S.V := image_subset_iff.mpr fun p hp => (ha p hp).1
  have ea : A.image Prod.snd ⊆ S.E := image_subset_iff.mpr fun p hp => (ha p hp).2.1
  have eb : B.image Prod.fst ⊆ S.E := image_subset_iff.mpr fun p hp => (hb p hp).1
  have fb : B.image Prod.snd ⊆ S.F := image_subset_iff.mpr fun p hp => (hb p hp).2.1
  have ee := union_subset ea eb
  rw [card_sdiff_of_subset va,card_sdiff_of_subset ee,card_sdiff_of_subset fb,
    Int.ofNat_sub (card_le_card va),Int.ofNat_sub (card_le_card ee),
    Int.ofNat_sub (card_le_card fb),card_union_of_disjoint hd,card_image_of_injOn av,
    card_image_of_injOn ae,card_image_of_injOn be,card_image_of_injOn bf]
  unfold Surface.chi
  omega

end Arche.Lessons.Astra.TreatisesHalvesZero.Counts
