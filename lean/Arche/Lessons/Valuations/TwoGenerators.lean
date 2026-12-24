import Arche.Lessons.Valuations.Dedekind

/-! Two generators, one of them free. -/

namespace Arche.Lessons.Valuations.TwoGenerators
open Dedekind

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

/-- Step 1. `J_i = I ∏_{j ≠ i} P_j` is not contained in `I P_i`. -/
lemma pick [DecidableEq (Ideal R)] (I : Ideal R) (hI : I ≠ ⊥) (s : Finset (Ideal R))
    (hs : ∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime) (P : Ideal R) (hP : P ∈ s) :
    ∃ b ∈ I * ∏ Q ∈ s.erase P, Q, b ∉ I * P := by
  refine Set.not_subset.mp fun le => ?_
  obtain ⟨Q, hQ, QP⟩ := (hs P hP).2.prod_le.mp ((allInv_of_dedekind I hI).cancel_le le)
  obtain ⟨ne, hQ⟩ := Finset.mem_erase.mp hQ
  exact ne (((hs Q hQ).2.isMaximal (hs Q hQ).1).eq_of_le (hs P hP).2.ne_top QP)

omit [IsDedekindDomain R] in
/-- Step 1. The sum of the `b_i` lies in `I` and in no `I P_i`: for `j ≠ i` the summand `b_j` lies
in `I P_i`, and `b_i` does not. -/
lemma sum_avoids [DecidableEq (Ideal R)] (I : Ideal R) (s : Finset (Ideal R)) (b : Ideal R → R)
    (hb : ∀ P ∈ s, b P ∈ I * ∏ Q ∈ s.erase P, Q) (hbP : ∀ P ∈ s, b P ∉ I * P) :
    ∑ P ∈ s, b P ∈ I ∧ ∀ P ∈ s, ∑ Q ∈ s, b Q ∉ I * P := by
  refine ⟨Submodule.sum_mem _ fun P hP => Ideal.mul_le_left (hb P hP), fun P hP h => ?_⟩
  have split : ∑ Q ∈ s, b Q = b P + ∑ Q ∈ s.erase P, b Q := (Finset.add_sum_erase s b hP).symm
  rw [split] at h
  have rest : ∑ Q ∈ s.erase P, b Q ∈ I * P := Submodule.sum_mem _ fun Q hQ => ?_
  · exact hbP P hP (((I * P).add_mem_iff_left rest).mp h)
  obtain ⟨ne, hQ⟩ := Finset.mem_erase.mp hQ
  have le : ∏ Q' ∈ s.erase Q, Q' ≤ P := Ideal.le_of_dvd (Finset.dvd_prod_of_mem
    (fun Q' : Ideal R => Q') (Finset.mem_erase.mpr ⟨ne.symm, hP⟩))
  exact Ideal.mul_mono_right le (hb Q hQ)

/-- Step 1. Part (b): an element of `I` outside all `I P`. -/
lemma avoid (I : Ideal R) (hI : I ≠ ⊥) (s : Finset (Ideal R))
    (hs : ∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime) :
    ∃ b ∈ I, ∃ L : Ideal R, Ideal.span {b} = I * L ∧ ∀ P ∈ s, ¬ L ≤ P := by
  classical
  have ex (P : Ideal R) : ∃ b, P ∈ s → b ∈ I * ∏ Q ∈ s.erase P, Q ∧ b ∉ I * P := by
    by_cases hP : P ∈ s
    · obtain ⟨b, h⟩ := pick I hI s hs P hP
      exact ⟨b, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose b hb using ex
  obtain ⟨bI, bP⟩ := sum_avoids I s b (fun P hP => (hb P hP).1) fun P hP => (hb P hP).2
  obtain ⟨L, hL⟩ :=
    (allInv_of_dedekind I hI).divides ((Ideal.span_singleton_le_iff_mem I).mpr bI)
  have mem : ∑ P ∈ s, b P ∈ I * L := by rw [← hL]; exact Ideal.mem_span_singleton_self _
  exact ⟨∑ P ∈ s, b P, bI, L, hL, fun P hP le => bP P hP (Ideal.mul_mono_right le mem)⟩

/-- Step 2. Part (a). The prime ideals that contain `J ≠ 0` are factors of `J`. -/
lemma second (I : Ideal R) (a : R) (ha : a ∈ I) (a0 : a ≠ 0) :
    ∃ b ∈ I, I = Ideal.span {a, b} := by
  classical
  have hI : I ≠ ⊥ := fun h => a0 (Ideal.mem_bot.mp (h ▸ ha))
  obtain ⟨J, hJ⟩ := (allInv_of_dedekind I hI).divides ((Ideal.span_singleton_le_iff_mem I).mpr ha)
  have J0 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ; exact a0 hJ
  obtain ⟨t, ht, et⟩ := products_of_dedekind J J0
  have t0 {P} (hP : P ∈ t) : P ≠ ⊥ := fun h =>
    J0 (le_bot_iff.mp (h ▸ et ▸ prod_le_factor hP))
  obtain ⟨b, hb, L, hL, no⟩ := avoid I hI t.toFinset fun P hP =>
    ⟨t0 (Multiset.mem_toFinset.mp hP), ht P (Multiset.mem_toFinset.mp hP)⟩
  -- No maximal ideal contains `J + L`.
  have top : J ⊔ L = ⊤ := by
    by_contra ne
    obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨Q, hQ, QM⟩ := hM.isPrime.multiset_prod_le.mp (et.trans_le (le_sup_left.trans le))
    have eq : Q = M := ((ht Q hQ).isMaximal (t0 hQ)).eq_of_le hM.ne_top QM
    exact no Q (Multiset.mem_toFinset.mpr hQ) (eq ▸ le_sup_right.trans le)
  refine ⟨b, hb, ?_⟩
  rw [Ideal.span_insert, hJ, hL, ← Ideal.mul_sup, top, Ideal.mul_top]

/-- Step 2. Part (c): take all nonzero prime ideals. If `0` is a maximal ideal, `R` is a field, and
`(1)` is the only nonzero ideal. -/
lemma principal (fin : {P : Ideal R | P.IsPrime}.Finite) (I : Ideal R) :
    ∃ b, I = Ideal.span {b} := by
  classical
  by_cases hI : I = ⊥
  · exact ⟨0, by simp [hI]⟩
  obtain ⟨b, -, L, hL, no⟩ := avoid I hI (fin.toFinset.erase ⊥) fun P hP =>
    ⟨Finset.ne_of_mem_erase hP, fin.mem_toFinset.mp (Finset.mem_of_mem_erase hP)⟩
  by_cases top : L = ⊤
  · exact ⟨b, by rw [hL, top, Ideal.mul_top]⟩
  obtain ⟨M, hM, le⟩ := Ideal.exists_le_maximal L top
  by_cases M0 : M = ⊥
  · refine ⟨1, ?_⟩
    rw [Ideal.span_singleton_one]
    by_contra ne
    exact hI ((hM.eq_of_le ne (M0 ▸ bot_le)).symm.trans M0)
  · exact absurd le (no M (Finset.mem_erase.mpr ⟨M0, fin.mem_toFinset.mpr hM.isPrime⟩))

variable (R) in
/-- `ring.valuations.two-generators.proof`, parts (a), (b) and (c). -/
theorem twoGenerators :
    (∀ I : Ideal R, ∀ a ∈ I, a ≠ 0 → ∃ b ∈ I, I = Ideal.span {a, b}) ∧
    (∀ I : Ideal R, I ≠ ⊥ → ∀ s : Finset (Ideal R), (∀ P ∈ s, P ≠ ⊥ ∧ P.IsPrime) →
      ∃ b ∈ I, ∃ L : Ideal R, Ideal.span {b} = I * L ∧ ∀ P ∈ s, ¬ L ≤ P) ∧
    ({P : Ideal R | P.IsPrime}.Finite → ∀ I : Ideal R, ∃ b, I = Ideal.span {b}) :=
  ⟨second, avoid, principal⟩

end Arche.Lessons.Valuations.TwoGenerators
