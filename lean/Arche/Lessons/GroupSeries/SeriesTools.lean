import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Nth
import Arche.Lessons.GroupSeries.FactorTools

/-! Terms, refinement and equivalence of series for `Arche.Lessons.GroupSeries.Tools`: see the list
of lemmas there. -/

namespace Arche.Lessons.GroupSeries.Tools

open Arche.Lessons.GroupSeries.Defs

universe u v w

section SeriesTools

open Series

variable {G : Type u} [Group G] {G' : Type v} [Group G']

/-- The `i`-th term of `S`, for a natural number `i`; it is trivial beyond the length. -/
def tm (S : Series G) (i : ℕ) : Subgroup G := S.term ⟨min i S.length, by omega⟩

@[simp] theorem tm_val (S : Series G) (i : Fin (S.length + 1)) : tm S i = S.term i :=
  congrArg S.term (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ i.2)))

theorem term_castSucc (S : Series G) (i : Fin S.length) : S.term i.castSucc = tm S i :=
  (tm_val S i.castSucc).symm

theorem term_succ (S : Series G) (i : Fin S.length) : S.term i.succ = tm S (i + 1) :=
  (tm_val S i.succ).symm

@[simp] theorem tm_zero (S : Series G) : tm S 0 = ⊤ := (tm_val S 0).trans S.first

theorem tm_of_le (S : Series G) {i : ℕ} (h : S.length ≤ i) : tm S i = ⊥ := by
  rw [← S.last]; exact congrArg S.term (Fin.ext (Nat.min_eq_right h))

@[simp] theorem tm_length (S : Series G) : tm S S.length = ⊥ := tm_of_le S le_rfl

theorem tm_antitone (S : Series G) : Antitone (tm S) := antitone_nat_of_succ_le fun i => by
  rcases lt_or_ge i S.length with h | h
  · simpa only [term_succ, term_castSucc] using S.step ⟨i, h⟩
  · rw [tm_of_le S h, tm_of_le S (by omega)]

theorem term_antitone (S : Series G) : Antitone S.term := fun i j h => by
  rw [← tm_val, ← tm_val]; exact tm_antitone S h

/-- The series with the terms `f 0 ≥ f 1 ≥ ⋯ ≥ f n`. -/
def mkSeries (n : ℕ) (f : ℕ → Subgroup G) (h0 : f 0 = ⊤) (hn : f n = ⊥)
    (hs : ∀ i < n, f (i + 1) ≤ f i) : Series G :=
  ⟨n, fun i => f i, h0, hn, fun i => hs i i.2⟩

@[simp] theorem length_mkSeries {n : ℕ} {f : ℕ → Subgroup G} {h0 : f 0 = ⊤} {hn : f n = ⊥}
    {hs : ∀ i < n, f (i + 1) ≤ f i} : (mkSeries n f h0 hn hs).length = n := rfl

theorem tm_mkSeries {n : ℕ} {f : ℕ → Subgroup G} {h0 : f 0 = ⊤} {hn : f n = ⊥}
    {hs : ∀ i < n, f (i + 1) ≤ f i} {i : ℕ} (h : i ≤ n) : tm (mkSeries n f h0 hn hs) i = f i :=
  congrArg f (Nat.min_eq_left h)

theorem series_ext {S T : Series G} (hl : S.length = T.length)
    (h : ∀ i ≤ S.length, tm S i = tm T i) : S = T := by
  obtain ⟨n, s, _, _, _⟩ := S
  obtain ⟨m, t, _, _, _⟩ := T
  obtain rfl : n = m := hl
  congr
  funext i
  have := h i (Nat.le_of_lt_succ i.2)
  rwa [tm_val, tm_val] at this

theorem isSubnormal_iff {S : Series G} :
    S.IsSubnormal ↔ ∀ i < S.length, ((tm S (i + 1)).subgroupOf (tm S i)).Normal := by
  simp only [IsSubnormal, normal_iff, term_succ, term_castSucc, Fin.forall_iff]

theorem isNormal_iff {S : Series G} : S.IsNormal ↔ ∀ i, (tm S i).Normal :=
  ⟨fun h _ => h _, fun h i => tm_val S i ▸ h i⟩

theorem strict_iff {S : Series G} : S.Strict ↔ ∀ i < S.length, tm S (i + 1) ≠ tm S i := by
  simp only [Strict, term_succ, term_castSucc, Fin.forall_iff]

theorem factorsHave_iff {P : ∀ (Q : Type u) [Group Q], Prop} {S : Series G} :
    S.FactorsHave P ↔ ∀ i < S.length, FactorHas P (tm S i) (tm S (i + 1)) := by
  simp only [FactorsHave, term_succ, term_castSucc, Fin.forall_iff]

theorem isSubnormal_of_factorsHave {P : ∀ (Q : Type u) [Group Q], Prop} {S : Series G}
    (h : S.FactorsHave P) : S.IsSubnormal := fun i => (h i).1

theorem isSubnormal_of_isNormal {S : Series G} (h : S.IsNormal) : S.IsSubnormal :=
  fun i => normal_of_normal (h i.succ)

theorem tm_lt_of_strict {S : Series G} (h : S.Strict) {i j : ℕ} (hij : i < j) (hj : j ≤ S.length) :
    tm S j < tm S i :=
  lt_of_le_of_lt (tm_antitone S hij) (lt_of_le_of_ne (tm_antitone S i.le_succ)
    (strict_iff.1 h i (by omega)))

theorem refines_iff {T S : Series G} : T.Refines S ↔ ∃ j : ℕ → ℕ, j 0 = 0 ∧
    j S.length = T.length ∧ (∀ i < S.length, j i < j (i + 1)) ∧
    ∀ i ≤ S.length, tm S i = tm T (j i) := by
  constructor
  · rintro ⟨j, hj, h0, hl, h⟩
    have e : ∀ i (hi : i ≤ S.length), (⟨min i S.length, by omega⟩ : Fin (S.length + 1)) =
      ⟨i, by omega⟩ := fun i hi => Fin.ext (Nat.min_eq_left hi)
    refine ⟨fun i => j ⟨min i S.length, by omega⟩, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩
    · exact congrArg Fin.val h0
    · dsimp only; rw [e _ le_rfl]; exact congrArg Fin.val hl
    · dsimp only; rw [e i hi.le, e (i + 1) hi]; exact hj (Nat.lt_succ_self i)
    · rw [tm_val, ← h]; rfl
  · rintro ⟨j, h0, hl, hj, h⟩
    have hm : ∀ a b, a < b → b ≤ S.length → j a < j b := fun a b hab => by
      induction b, hab using Nat.le_induction with
      | base => exact fun hb => hj a hb
      | succ b _ ih => exact fun hb => (ih (by omega)).trans (hj b hb)
    have hb : ∀ i ≤ S.length, j i ≤ T.length := fun i hi => by
      rcases hi.eq_or_lt with rfl | hi
      · exact hl.le
      · exact hl ▸ (hm i _ hi le_rfl).le
    refine ⟨fun i => ⟨j i, Nat.lt_succ_of_le (hb i (Nat.le_of_lt_succ i.2))⟩,
      fun a b hab => hm a b hab (Nat.le_of_lt_succ b.2), Fin.ext h0, Fin.ext hl, fun i => ?_⟩
    rw [← tm_val, ← tm_val]; exact h i (Nat.le_of_lt_succ i.2)

theorem refines_refl (S : Series G) : S.Refines S := ⟨id, strictMono_id, rfl, rfl, fun _ => rfl⟩

theorem refines_trans {S T U : Series G} (h : T.Refines S) (h' : U.Refines T) : U.Refines S := by
  obtain ⟨j, a, b, c, d⟩ := h
  obtain ⟨j', a', b', c', d'⟩ := h'
  exact ⟨j' ∘ j, a'.comp a, by simp [b, b'], by simp [c, c'], fun i => by simp [d, d']⟩

theorem refines_of_strict {S T : Series G} (hS : S.Strict) (hT : T.Strict)
    (h : ∀ i, ∃ k, S.term i = T.term k) : T.Refines S := by
  choose j hj using h
  have inj : Function.Injective T.term := fun a b hab => by
    rcases lt_trichotomy a b with h | h | h
    · have := tm_lt_of_strict hT h (Nat.le_of_lt_succ b.2)
      rw [tm_val, tm_val, hab] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := tm_lt_of_strict hT h (Nat.le_of_lt_succ a.2)
      rw [tm_val, tm_val, hab] at this; exact absurd this (lt_irrefl _)
  refine ⟨j, fun a b hab => ?_, inj ?_, inj ?_, hj⟩
  · have := tm_lt_of_strict hS hab (Nat.le_of_lt_succ b.2)
    rw [tm_val, tm_val, hj, hj] at this
    exact lt_of_not_ge fun hle => this.not_ge (term_antitone T hle)
  · rw [← hj, S.first, T.first]
  · rw [← hj, S.last, T.last]

theorem equivalent_of_param {ι : Type*} {S : Series G} {T : Series G'} (e : ι ≃ Fin S.length)
    (e' : ι ≃ Fin T.length) (h : ∀ x, FactorIso (tm S (e x)) (tm S (e x + 1)) (tm T (e' x))
      (tm T (e' x + 1))) : S.Equivalent T :=
  ⟨e.symm.trans e', fun i => by
    simpa only [term_succ, term_castSucc, Equiv.trans_apply, Equiv.apply_symm_apply]
      using h (e.symm i)⟩

theorem equivalent_refl {S : Series G} (h : S.IsSubnormal) : S.Equivalent S :=
  ⟨Equiv.refl _, fun i => factorIso_refl (h i)⟩

theorem equivalent_symm {S : Series G} {T : Series G'} (h : S.Equivalent T) : T.Equivalent S :=
  let ⟨σ, h⟩ := h
  ⟨σ.symm, fun i => by simpa only [Equiv.apply_symm_apply] using factorIso_symm (h (σ.symm i))⟩

theorem equivalent_trans {G'' : Type w} [Group G''] {S : Series G} {T : Series G'}
    {U : Series G''} (h : S.Equivalent T) (h' : T.Equivalent U) : S.Equivalent U :=
  let ⟨σ, h⟩ := h; let ⟨τ, h'⟩ := h'; ⟨σ.trans τ, fun i => factorIso_trans (h i) (h' (σ i))⟩

theorem length_eq_of_equivalent {S : Series G} {T : Series G'} (h : S.Equivalent T) :
    S.length = T.length := let ⟨σ, _⟩ := h; by simpa using Fintype.card_congr σ

theorem prod_relIndex (S : Series G) :
    ∏ i : Fin S.length, (S.term i.succ).relIndex (S.term i.castSucc) = Nat.card G := by
  have h : ∀ k, ∏ i ∈ Finset.range k, (tm S (i + 1)).relIndex (tm S i) = (tm S k).index := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, mul_comm]
      exact Subgroup.relIndex_mul_index (tm_antitone S k.le_succ)
  simp only [term_succ, term_castSucc]
  rw [Fin.prod_univ_eq_prod_range (fun i => (tm S (i + 1)).relIndex (tm S i)), h, tm_length,
    Subgroup.index_bot]

end SeriesTools

end Arche.Lessons.GroupSeries.Tools
