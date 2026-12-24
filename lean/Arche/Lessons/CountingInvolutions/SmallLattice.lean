import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
The subgroup lattices of `C₃ × C₃` and `S₃`: in both there are four subgroups between the smallest
and the largest, and no two of the four are comparable.
-/

namespace Arche.Lessons.CountingInvolutions.SmallLattice

open Subgroup

/-- The elements between the smallest and the largest. -/
abbrev Mid (L : Type*) [PartialOrder L] [BoundedOrder L] := {k : L // k ≠ ⊥ ∧ k ≠ ⊤}

open Classical in
/-- The extension of a map between the middle elements. -/
noncomputable def f {K K' : Type*} [PartialOrder K] [BoundedOrder K] [PartialOrder K']
    [BoundedOrder K'] (τ : Mid K → Mid K') (k : K) : K' :=
  if h : k = ⊥ then ⊥ else if h' : k = ⊤ then ⊤ else τ ⟨k, h, h'⟩

lemma cases {K : Type*} [PartialOrder K] [BoundedOrder K] (k : K) :
    k = ⊥ ∨ k = ⊤ ∨ ∃ m : Mid K, k = m := by
  by_cases h : k = ⊥
  · exact .inl h
  by_cases h' : k = ⊤
  · exact .inr (.inl h')
  · exact .inr (.inr ⟨⟨k, h, h'⟩, rfl⟩)

/-- If the middle elements are pairwise incomparable in both orders, every bijection between them,
extended by the smallest and the largest element, is an isomorphism. -/
theorem extend {L L' : Type*} [PartialOrder L] [BoundedOrder L] [PartialOrder L'] [BoundedOrder L']
    [Nontrivial L] [Nontrivial L']
    (anti : ∀ a b : Mid L, a.1 ≤ b.1 → a = b) (anti' : ∀ a b : Mid L', a.1 ≤ b.1 → a = b)
    (σ : Mid L ≃ Mid L') :
    ∃ Φ : L ≃o L', Φ ⊥ = ⊥ ∧ Φ ⊤ = ⊤ ∧ ∀ k : Mid L, Φ k = σ k := by
  classical
  have fb : f σ ⊥ = ⊥ := by simp [f]
  have ft : f σ ⊤ = ⊤ := by simp [f]
  have fm (k : Mid L) : f σ k = σ k := by simp [f, k.2.1, k.2.2]
  have gb : f σ.symm ⊥ = ⊥ := by simp [f]
  have gt : f σ.symm ⊤ = ⊤ := by simp [f]
  have gm (k : Mid L') : f σ.symm k = σ.symm k := by simp [f, k.2.1, k.2.2]
  let e : L ≃ L' :=
    { toFun := f σ
      invFun := f σ.symm
      left_inv := fun k => by
        rcases cases k with rfl | rfl | ⟨m, rfl⟩
        · rw [fb, gb]
        · rw [ft, gt]
        · rw [fm, gm, σ.symm_apply_apply]
      right_inv := fun k => by
        rcases cases k with rfl | rfl | ⟨m, rfl⟩
        · rw [gb, fb]
        · rw [gt, ft]
        · rw [gm, fm, σ.apply_symm_apply] }
  refine ⟨⟨e, ?_⟩, fb, ft, fm⟩
  intro a b
  show f σ a ≤ f σ b ↔ a ≤ b
  rcases cases a with rfl | rfl | ⟨m, rfl⟩
  · simp [fb]
  · rcases cases b with rfl | rfl | ⟨n, rfl⟩
    · rw [ft, fb]; simp
    · simp
    · rw [ft, fm, top_le_iff, top_le_iff]; simp [n.2.2, (σ n).2.2]
  · rcases cases b with rfl | rfl | ⟨n, rfl⟩
    · rw [fb, fm, le_bot_iff, le_bot_iff]; simp [m.2.1, (σ m).2.1]
    · simp [ft]
    · rw [fm, fm]
      constructor
      · intro h
        rw [σ.injective (anti' _ _ h)]
      · intro h
        rw [anti _ _ h]

/-- Two subgroups of prime order with a common element other than `1` are equal. -/
lemma prime_eq {P : Type*} [Group P] [Finite P] {K L : Subgroup P} (hK : (Nat.card K).Prime)
    (hL : (Nat.card L).Prime) {k : P} (k1 : k ≠ 1) (kK : k ∈ K) (kL : k ∈ L) : K = L := by
  have gen {K : Subgroup P} (hK : (Nat.card K).Prime) (kK : k ∈ K) : zpowers k = K := by
    have le : zpowers k ≤ K := by rwa [zpowers_le]
    refine eq_of_le_of_card_ge le ?_
    rcases (Nat.dvd_prime hK).mp (card_dvd_of_le le) with h | h
    · rw [Nat.card_zpowers, orderOf_eq_one_iff] at h
      exact absurd h k1
    · exact h.ge
  rw [← gen hK kK, gen hL kL]

/-- Four elements of prime order whose groups cover `P`, in a group whose proper nontrivial
subgroups have prime order, name all the middle subgroups. -/
lemma four {P : Type*} [Group P] [Finite P] (g : Fin 4 → P) (o : ∀ n, (orderOf (g n)).Prime)
    (cover : ∀ k : P, ∃ n, k ∈ zpowers (g n)) (diff : ∀ n m, g n ∈ zpowers (g m) → n = m)
    (pr : ∀ K : Subgroup P, K ≠ ⊥ → K ≠ ⊤ → (Nat.card K).Prime)
    (big : ∀ n, orderOf (g n) < Nat.card P) :
    (∀ a b : Mid (Subgroup P), a.1 ≤ b.1 → a = b) ∧
    ∃ e : Fin 4 ≃ Mid (Subgroup P), ∀ n, (e n).1 = zpowers (g n) := by
  have g1 (n) : g n ≠ 1 := fun h => by have := o n; rw [h, orderOf_one] at this; exact Nat.not_prime_one this
  have oz (n) : (Nat.card (zpowers (g n))).Prime := by rw [Nat.card_zpowers]; exact o n
  constructor
  · intro a b h
    obtain ⟨k, hk, k1⟩ := (bot_or_exists_ne_one a.1).resolve_left a.2.1
    exact Subtype.ext (prime_eq (pr _ a.2.1 a.2.2) (pr _ b.2.1 b.2.2) k1 hk (h hk))
  · let f (n : Fin 4) : Mid (Subgroup P) := ⟨zpowers (g n), by simpa using g1 n, fun h => by
      have := big n
      rw [← Nat.card_zpowers, h, card_top] at this
      omega⟩
    refine ⟨Equiv.ofBijective f ⟨fun n m h => ?_, fun a => ?_⟩, fun n => rfl⟩
    · exact diff n m (congrArg Subtype.val h ▸ mem_zpowers (g n) : g n ∈ (f m).1)
    · obtain ⟨k, hk, k1⟩ := (bot_or_exists_ne_one a.1).resolve_left a.2.1
      obtain ⟨n, hn⟩ := cover k
      exact ⟨n, Subtype.ext (prime_eq (oz n) (pr _ a.2.1 a.2.2) k1 hn hk)⟩

/-- `C₃ × C₃`. -/
abbrev C := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)
/-- `S₃`. -/
abbrev S := Equiv.Perm (Fin 3)

/-- Generators of the four subgroups of order 3. -/
def gC : Fin 4 → C := ![(.ofAdd 1, 1), (1, .ofAdd 1), (.ofAdd 1, .ofAdd 1), (.ofAdd 1, .ofAdd 2)]
/-- A 3-cycle and the three transpositions. -/
def gS : Fin 4 → S := ![finRotate 3, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2]

lemma mem_pow {P : Type*} [Group P] {g k : P} (h : ∃ i : Fin 3, g ^ (i : ℕ) = k) : k ∈ zpowers g := by
  obtain ⟨i, rfl⟩ := h; exact pow_mem (mem_zpowers g) _

lemma pow_of_mem {P : Type*} [Group P] {g k : P} {o : ℕ} (ho : g ^ o = 1) (o0 : 0 < o) (o3 : o ≤ 3)
    (h : k ∈ zpowers g) : ∃ i : Fin 3, g ^ (i : ℕ) = k := by
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp h
  have nn : 0 ≤ n % o := Int.emod_nonneg _ (by omega)
  have lt : n % o < o := Int.emod_lt_of_pos _ (by omega)
  refine ⟨⟨(n % o).toNat, by omega⟩, ?_⟩
  show g ^ (n % o).toNat = g ^ n
  rw [← zpow_natCast, Int.toNat_of_nonneg nn]
  conv_rhs => rw [← Int.emod_add_mul_ediv n o, zpow_add, zpow_mul, zpow_natCast, ho, one_zpow, mul_one]

lemma oC (n) : orderOf (gC n) = 3 := by
  have := Fact.mk Nat.prime_three
  exact orderOf_eq_prime (by revert n; decide) (by revert n; decide)

lemma oS0 : orderOf (gS 0) = 3 := by
  have := Fact.mk Nat.prime_three
  exact orderOf_eq_prime (by decide) (by decide)

lemma oS (n) (h : n ≠ 0) : orderOf (gS n) = 2 :=
  orderOf_eq_prime (by revert n; decide) (by revert n; decide)

lemma cardC : Nat.card C = 9 := by rw [Nat.card_eq_fintype_card]; rfl
lemma cardS : Nat.card S = 6 := by rw [Nat.card_eq_fintype_card]; rfl

lemma oS_or (n) : orderOf (gS n) = 3 ∨ orderOf (gS n) = 2 := by
  by_cases h : n = 0
  · exact .inl (h ▸ oS0)
  · exact .inr (oS n h)

lemma fourC :
    (∀ a b : Mid (Subgroup C), a.1 ≤ b.1 → a = b) ∧
    ∃ e : Fin 4 ≃ Mid (Subgroup C), ∀ n, (e n).1 = zpowers (gC n) := four gC (fun n => by rw [oC]; exact Nat.prime_three)
  (fun k => by
    have : ∀ k : C, ∃ n, ∃ i : Fin 3, gC n ^ (i : ℕ) = k := by decide
    obtain ⟨n, h⟩ := this k; exact ⟨n, mem_pow h⟩)
  (fun n m h => by
    have : ∀ n m, (∃ i : Fin 3, gC m ^ (i : ℕ) = gC n) → n = m := by decide
    exact this n m (pow_of_mem (o := 3) (by have h := pow_orderOf_eq_one (gC m); rw [oC] at h; exact h) three_pos le_rfl h))
  (fun K b t => by
    have d := card_subgroup_dvd_card K
    have h1 : Nat.card K ≠ 1 := fun h => b (card_eq_one.mp h)
    have h9 : Nat.card K ≠ Nat.card C := fun h => t (eq_top_of_card_eq K h)
    rw [cardC] at d h9
    have le := Nat.le_of_dvd (by norm_num) d
    interval_cases Nat.card K <;> first | omega | norm_num)
  (fun n => by rw [oC, cardC]; norm_num)

lemma fourS :
    (∀ a b : Mid (Subgroup S), a.1 ≤ b.1 → a = b) ∧
    ∃ e : Fin 4 ≃ Mid (Subgroup S), ∀ n, (e n).1 = zpowers (gS n) := four gS (fun n => by rcases oS_or n with h | h <;> rw [h] <;> norm_num)
  (fun k => by
    have : ∀ k : S, ∃ n, ∃ i : Fin 3, gS n ^ (i : ℕ) = k := by decide
    obtain ⟨n, h⟩ := this k; exact ⟨n, mem_pow h⟩)
  (fun n m h => by
    have : ∀ n m, (∃ i : Fin 3, gS m ^ (i : ℕ) = gS n) → n = m := by decide
    exact this n m (pow_of_mem (pow_orderOf_eq_one _) (orderOf_pos _)
      (by rcases oS_or m with h | h <;> rw [h]; norm_num) h))
  (fun K b t => by
    have d := card_subgroup_dvd_card K
    have h1 : Nat.card K ≠ 1 := fun h => b (card_eq_one.mp h)
    have h9 : Nat.card K ≠ Nat.card S := fun h => t (eq_top_of_card_eq K h)
    rw [cardS] at d h9
    have le := Nat.le_of_dvd (by norm_num) d
    interval_cases Nat.card K <;> first | omega | norm_num)
  (fun n => by rw [cardS]; rcases oS_or n with h | h <;> rw [h] <;> norm_num)

/-- The small example: four middle subgroups on both sides, with the stated orders, and every
bijection between them extends to an isomorphism of lattices. -/
theorem small :
    (∃ e : Fin 4 ≃ Mid (Subgroup C), ∀ n, Nat.card (e n).1 = 3) ∧
    (∃ e : Fin 4 ≃ Mid (Subgroup S), Nat.card (e 0).1 = 3 ∧ ∀ n ≠ 0, Nat.card (e n).1 = 2) ∧
    (∀ a b : Mid (Subgroup C), a.1 ≤ b.1 → a = b) ∧
    (∀ a b : Mid (Subgroup S), a.1 ≤ b.1 → a = b) ∧
    (∀ σ : Mid (Subgroup C) ≃ Mid (Subgroup S), ∃ Φ : Subgroup C ≃o Subgroup S,
      Φ ⊥ = ⊥ ∧ Φ ⊤ = ⊤ ∧ ∀ k : Mid (Subgroup C), Φ k = σ k) ∧
    Nonempty (Subgroup C ≃o Subgroup S) ∧ Nat.card C ≠ Nat.card S := by
  obtain ⟨aC, eC, hC⟩ := fourC
  obtain ⟨aS, eS, hS⟩ := fourS
  refine ⟨⟨eC, fun n => by rw [hC, Nat.card_zpowers, oC]⟩,
    ⟨eS, by rw [hS, Nat.card_zpowers, oS0], fun n h => by rw [hS, Nat.card_zpowers, oS n h]⟩,
    aC, aS, extend aC aS, ?_, by rw [cardC, cardS]; norm_num⟩
  obtain ⟨Φ, -⟩ := extend aC aS (eC.symm.trans eS)
  exact ⟨Φ⟩

end Arche.Lessons.CountingInvolutions.SmallLattice
