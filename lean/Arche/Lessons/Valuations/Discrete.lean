import Arche.Lessons.Valuations.Shared
import Mathlib.RingTheory.Noetherian.Basic

/-! Valuations with integers as values. -/

namespace Arche.Lessons.Valuations.Discrete
open Shared

variable {R K Γ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] {v : AddValuation K (WithTop Γ)}

omit [IsDomain R] in
lemma value_ne_top {a : R} (ha : a ≠ 0) : v (algebraMap R K a) ≠ ⊤ :=
  v.ne_top_iff.mpr (by simpa using ha)

/-- Step 1. (a) implies (b): an element of `I` with the least value generates `I`. -/
lemma principal_of_integers (h : IsRingOf R v) (φ : Γ ≃+o ℤ) (I : Ideal R) :
    ∃ a, I = Ideal.span {a} := by
  classical
  by_cases hI : I = ⊥
  · exact ⟨0, by simp [hI]⟩
  -- The values of the elements are integers `≥ 0`.
  have value (a : R) (ha : a ≠ 0) :
      ∃ n : ℕ, v (algebraMap R K a) = (φ.symm n : WithTop Γ) := by
    obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (value_ne_top (v := v) ha)
    have pos : 0 ≤ γ := by
      have := (h (algebraMap R K a)).mpr ⟨a, rfl⟩
      rw [← hγ] at this; exact_mod_cast this
    have pos' : 0 ≤ φ γ := by simpa using OrderHomClass.mono φ pos
    refine ⟨(φ γ).toNat, ?_⟩
    rw [Int.toNat_of_nonneg pos', ← hγ]; simp
  obtain ⟨b, hb, b0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have ex : ∃ n : ℕ, ∃ a ∈ I, a ≠ 0 ∧ v (algebraMap R K a) = (φ.symm n : WithTop Γ) := by
    obtain ⟨n, hn⟩ := value b b0
    exact ⟨n, b, hb, b0, hn⟩
  obtain ⟨a, ha, -, va⟩ := Nat.find_spec ex
  refine ⟨a, le_antisymm (fun c hc => ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ha)⟩
  rw [Ideal.mem_span_singleton]
  by_cases c0 : c = 0
  · simp [c0]
  obtain ⟨m, hm⟩ := value c c0
  have le := Nat.find_min' ex ⟨c, hc, c0, hm⟩
  rw [dvd_iff h, va, hm, WithTop.coe_le_coe]
  exact OrderHomClass.mono φ.symm (by exact_mod_cast le)

/-- Step 2. In the Noetherian case every nonempty set of positive values has a least element. -/
lemma least_of_noetherian [IsNoetherianRing R] (h : IsRingOf R v)
    (onto : ∀ γ : Γ, ∃ x : K, v x = γ) (S : Set Γ) (ne : S.Nonempty) (pos : ∀ α ∈ S, 0 < α) :
    ∃ m ∈ S, ∀ α ∈ S, m ≤ α := by
  by_contra! no
  choose! next mem lt using no
  obtain ⟨α₀, h₀⟩ := ne
  let α : ℕ → Γ := fun n => next^[n] α₀
  have αS (n : ℕ) : α n ∈ S := by
    induction n with
    | zero => exact h₀
    | succ n ih => simp only [α, Function.iterate_succ_apply'] at ih ⊢; exact mem _ ih
  have desc (n : ℕ) : α (n + 1) < α n := by
    have := lt _ (αS n)
    simpa only [α, Function.iterate_succ_apply'] using this
  have ex (n : ℕ) : ∃ r : R, v (algebraMap R K r) = α n := by
    obtain ⟨x, hx⟩ := onto (α n)
    obtain ⟨r, rfl⟩ := (h x).mp (by rw [hx]; exact_mod_cast (pos _ (αS n)).le)
    exact ⟨r, hx⟩
  choose x hx using ex
  let chain : ℕ →o Ideal R := ⟨fun n => Ideal.span {x n}, monotone_nat_of_le_succ fun n => by
    rw [Ideal.span_singleton_le_span_singleton, dvd_iff h, hx, hx, WithTop.coe_le_coe]
    exact (desc n).le⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› chain
  have eq : Ideal.span {x (n + 1)} ≤ Ideal.span {x n} := (hn (n + 1) n.le_succ).ge
  rw [Ideal.span_singleton_le_span_singleton, dvd_iff h, hx, hx, WithTop.coe_le_coe] at eq
  exact absurd (desc n) (not_lt.mpr eq)

/-- Step 2. A least positive value `γ` exists, and every positive value is a multiple of it. -/
lemma generator_of_noetherian [IsNoetherianRing R] (h : IsRingOf R v)
    (onto : ∀ γ : Γ, ∃ x : K, v x = γ) (nf : ¬ IsField R) :
    ∃ γ : Γ, 0 < γ ∧ ∀ α, 0 < α → ∃ n : ℕ, α = (n + 1) • γ := by
  have ne : {α : Γ | 0 < α}.Nonempty := by
    obtain ⟨r, r0, hr⟩ := Ring.exists_not_isUnit_of_not_isField nf
    obtain ⟨α, hα⟩ := WithTop.ne_top_iff_exists.mp (value_ne_top (v := v) r0)
    refine ⟨α, ?_⟩
    by_contra le
    apply hr
    rw [isUnit_iff_dvd_one, dvd_iff h, map_one, v.map_one, ← hα]
    exact_mod_cast not_lt.mp le
  obtain ⟨γ, hγ, least⟩ := least_of_noetherian h onto _ ne fun _ h => h
  refine ⟨γ, hγ, fun α hα => ?_⟩
  obtain ⟨β, ⟨hβ, n, rfl⟩, min⟩ := least_of_noetherian h onto
    {β | 0 < β ∧ ∃ n : ℕ, β = α - n • γ} ⟨α, hα, 0, by simp⟩ fun _ h => h.1
  refine ⟨n, ?_⟩
  have step : α - (n + 1) • γ ≤ 0 := by
    by_contra! p
    have := min _ ⟨p, n + 1, rfl⟩
    rw [add_smul, one_smul, ← sub_sub] at this
    exact absurd this (not_le.mpr (sub_lt_self _ hγ))
  have le : α - n • γ ≤ γ := by
    rw [add_smul, one_smul, ← sub_sub, sub_nonpos] at step; exact step
  have eq := le_antisymm le (least _ hβ)
  rw [add_smul, one_smul]; exact eq_add_of_sub_eq' eq

/-- If every positive value is a multiple of `γ > 0`, then `Γ = ℤγ`, which is `ℤ` as an
ordered group. -/
lemma integers_of_generator {γ : Γ} (hγ : 0 < γ) (gen : ∀ α, 0 < α → ∃ n : ℕ, α = (n + 1) • γ) :
    ∃ φ : Γ ≃+o ℤ, φ γ = 1 := by
  let f : ℤ →+ Γ := zmultiplesHom Γ γ
  have fa (n : ℤ) : f n = n • γ := rfl
  have mono : StrictMono f := by
    intro m n hmn
    rw [fa, fa, ← sub_pos, ← sub_smul]
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hmn.le)
    rw [hk, natCast_zsmul]
    exact nsmul_pos hγ (by omega)
  have surj : Function.Surjective f := by
    intro α
    rcases lt_trichotomy 0 α with hα | rfl | hα
    · obtain ⟨n, hn⟩ := gen α hα
      exact ⟨n + 1, by rw [fa, hn]; exact_mod_cast natCast_zsmul γ (n + 1)⟩
    · exact ⟨0, map_zero f⟩
    · obtain ⟨n, hn⟩ := gen (-α) (neg_pos.mpr hα)
      refine ⟨-(n + 1), ?_⟩
      rw [fa, neg_smul, neg_eq_iff_eq_neg, hn]; exact_mod_cast natCast_zsmul γ (n + 1)
  let e : ℤ ≃+o Γ := { AddEquiv.ofBijective f ⟨mono.injective, surj⟩ with
    map_le_map_iff' := mono.le_iff_le }
  refine ⟨e.symm, ?_⟩
  have : e 1 = γ := by change f 1 = γ; rw [fa, one_smul]
  rw [← this]; exact e.symm_apply_apply 1

/-- `ring.valuations.discrete.proof`. Let `R` be the ring of the valuation `v`, not a field, and
let `Γ` be the value group. Then `Γ ≅ ℤ` as ordered groups, all ideals of `R` are principal, and
`R` is Noetherian, are the same condition. -/
theorem discrete (h : IsRingOf R v) (onto : ∀ γ : Γ, ∃ x : K, v x = γ) (nf : ¬ IsField R) :
    List.TFAE [Nonempty (Γ ≃+o ℤ), ∀ I : Ideal R, ∃ a, I = Ideal.span {a},
      IsNoetherianRing R] := by
  tfae_have 1 → 2 := fun ⟨φ⟩ => principal_of_integers h φ
  tfae_have 2 → 3 := fun p => (isNoetherianRing_iff_ideal_fg R).mpr fun I => by
    obtain ⟨a, rfl⟩ := p I
    exact ⟨{a}, by simp⟩
  tfae_have 3 → 1 := fun noeth => by
    obtain ⟨γ, hγ, gen⟩ := generator_of_noetherian h onto nf
    obtain ⟨φ, -⟩ := integers_of_generator hγ gen
    exact ⟨φ⟩
  tfae_finish

end Arche.Lessons.Valuations.Discrete
