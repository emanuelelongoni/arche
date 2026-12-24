import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Definitions for the Pfaffian and for matchings as sets of edges. No step of a proof of the
theorem on the Pfaffian is in this file. The numbers `1, …, 2n` are `Fin (2 * n)`. -/

namespace Arche.Lessons.GeneralMatchings.Pfaffian
open Finset Equiv

/-- A pairing, as the map that exchanges the two elements of each pair. -/
def Pairing (n : ℕ) := {π : Perm (Fin (2 * n)) // ∀ x, π (π x) = x ∧ π x ≠ x}

instance (n : ℕ) : Fintype (Pairing n) := inferInstanceAs (Fintype {_π : Perm _ // _})
instance (n : ℕ) : DecidableEq (Pairing n) := inferInstanceAs (DecidableEq {_π : Perm _ // _})

/-- The partitions of the numbers into pairs. -/
def IsPartition {n : ℕ} (P : Finset (Finset (Fin (2 * n)))) : Prop :=
  (∀ p ∈ P, #p = 2) ∧ ∀ x, ∃! p, p ∈ P ∧ x ∈ p

/-- The pairs of a pairing. -/
def pairs {n : ℕ} (π : Pairing n) : Finset (Finset (Fin (2 * n))) :=
  univ.image fun x => {x, π.1 x}

/-- Pairings in the sense of `Pairing` are the same as partitions into pairs. -/
theorem pairs_bijective (n : ℕ) :
    Set.BijOn (pairs (n := n)) Set.univ {P | IsPartition P} := by
  refine ⟨?_, ?_, ?_⟩
  · intro π _
    refine ⟨?_, fun x => ⟨{x, π.1 x}, by simp [pairs], ?_⟩⟩
    · intro p hp
      obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      exact card_pair (π.2 x).2.symm
    · rintro p ⟨hp, hx⟩
      obtain ⟨y, -, rfl⟩ := mem_image.mp hp
      rcases mem_insert.mp hx with rfl | h
      · rfl
      · rw [mem_singleton.mp h, (π.2 y).1, pair_comm]
  · intro π _ ρ _ h
    refine Subtype.ext (Equiv.ext fun x => ?_)
    have m : ({x, π.1 x} : Finset _) ∈ pairs ρ := by rw [← h]; simp [pairs]
    obtain ⟨y, -, e⟩ := mem_image.mp m
    have hx : x ∈ ({y, ρ.1 y} : Finset _) := by rw [e]; simp
    have hp : π.1 x ∈ ({y, ρ.1 y} : Finset _) := by rw [e]; simp
    have ne := (π.2 x).2
    simp only [mem_insert, mem_singleton] at hx hp
    rcases hx with rfl | rfl <;> rcases hp with q | q
    · exact (ne q).elim
    · exact q
    · rw [q, (ρ.2 y).1]
    · exact (ne q).elim
  · rintro P ⟨two, cover⟩
    have ex : ∀ x, ∃ y, y ≠ x ∧ ({x, y} : Finset _) ∈ P := by
      intro x
      obtain ⟨p, ⟨hp, hx⟩, -⟩ := cover x
      obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp (two p hp)
      rcases mem_insert.mp hx with rfl | h
      · exact ⟨b, ne.symm, hp⟩
      · rw [mem_singleton.mp h]
        exact ⟨a, ne, by rwa [pair_comm]⟩
    choose f ne mem using ex
    have inv : Function.Involutive f := by
      intro x
      have e := (cover (f x)).unique ⟨mem x, by simp⟩ ⟨mem (f x), by simp⟩
      have : f (f x) ∈ ({x, f x} : Finset _) := by rw [e]; simp
      simpa [ne (f x)] using this
    refine ⟨⟨inv.toPerm f, fun x => ⟨inv x, ne x⟩⟩, trivial, ?_⟩
    ext p
    constructor
    · intro hp
      obtain ⟨x, -, rfl⟩ := mem_image.mp hp
      exact mem x
    · intro hp
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [two p hp]; norm_num : 0 < #p)
      rw [(cover x).unique ⟨hp, hx⟩ ⟨mem x, by simp⟩]
      exact mem_image.mpr ⟨x, mem_univ _, rfl⟩

/-- The place `2k + r` in the sequence `i₁, j₁, i₂, j₂, …`, counted from `0`. -/
def slot {n : ℕ} : Fin n × Fin 2 ≃ Fin (2 * n) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))

lemma slot_val {n : ℕ} (k : Fin n) (r : Fin 2) : (slot (k, r)).val = r + 2 * k := rfl

/-- A sequence `c₁, c₂ | c₃, c₄ | …` that contains each number once. -/
abbrev Word (n : ℕ) := Fin n × Fin 2 ≃ Fin (2 * n)

/-- The pairs of the sequence are the pairs of the pairing. -/
def Writes {n : ℕ} (c : Word n) (π : Pairing n) : Prop := ∀ k, π.1 (c (k, 0)) = c (k, 1)

/-- `i_k < j_k` for each `k`, and `i₁ < ⋯ < iₙ`. -/
def Normal {n : ℕ} (c : Word n) : Prop :=
  (∀ k, c (k, 0) < c (k, 1)) ∧ StrictMono fun k => c (k, 0)

/-- Each pairing is written in the normal order in exactly one way. -/
theorem exists_normal {n : ℕ} (π : Pairing n) : ∃! c : Word n, Writes c π ∧ Normal c := by
  let S := univ.filter fun x => x < π.1 x
  have hS : #S = n := by
    have e : #S = #(univ.filter fun x => ¬ x < π.1 x) := by
      refine card_bij (fun x _ => π.1 x) ?_ (fun _ _ _ _ h => π.1.injective h) ?_
      · intro x hx
        simp only [S, mem_filter, mem_univ, true_and] at hx ⊢
        rw [(π.2 x).1]
        exact hx.not_gt
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        exact ⟨π.1 x, by simpa [S, (π.2 x).1] using lt_of_le_of_ne (not_lt.mp hx) (π.2 x).2,
          (π.2 x).1⟩
    have t := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * n))))
      (fun x => x < π.1 x)
    rw [card_univ, Fintype.card_fin] at t
    change #S + _ = _ at t
    omega
  let i := S.orderEmbOfFin hS
  have hi (k) : i k < π.1 (i k) := (mem_filter.mp (S.orderEmbOfFin_mem hS k)).2
  let g : Fin n × Fin 2 → Fin (2 * n) := fun p => if p.2 = 0 then i p.1 else π.1 (i p.1)
  have inj : Function.Injective g := by
    rintro ⟨k, r⟩ ⟨l, s⟩ h
    have hk := hi k
    have hl := hi l
    fin_cases r <;> fin_cases s <;> simp [g] at h ⊢
    · exact h
    · rw [h, (π.2 _).1] at hk; exact hk.asymm hl
    · rw [← h, (π.2 _).1] at hl; exact hl.asymm hk
    · exact h
  have bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr ⟨inj, by simp [mul_comm]⟩
  refine ⟨Equiv.ofBijective g bij, ⟨fun k => by simp [g], fun k => by simpa [g] using hi k,
    fun k l h => by simpa [g] using h⟩, ?_⟩
  rintro d ⟨w, lt, mono⟩
  have e : (fun k => d (k, 0)) = i :=
    orderEmbOfFin_unique hS (fun k => by simpa [S, w k] using lt k) mono
  ext ⟨k, r⟩ : 1
  have ek := congrFun e k
  fin_cases r
  · simpa [g] using ek
  · simpa [g, ← ek] using (w k).symm

/-- The normal order of a pairing. -/
noncomputable def normal {n : ℕ} (π : Pairing n) : Word n := (exists_normal π).choose

lemma normal_spec {n : ℕ} (π : Pairing n) : Writes (normal π) π ∧ Normal (normal π) :=
  (exists_normal π).choose_spec.1

lemma normal_unique {n : ℕ} {π : Pairing n} {c : Word n} (w : Writes c π) (h : Normal c) :
    c = normal π := (exists_normal π).unique ⟨w, h⟩ (normal_spec π)

/-- The sign of `1, 2, … ↦ c₁, c₂, …` times `a_{c₁c₂} a_{c₃c₄} ⋯`. -/
def term {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (c : Word n) : R :=
  ((Perm.sign (slot.symm.trans c) : ℤ) : R) * ∏ k, A (c (k, 0)) (c (k, 1))

/-- The Pfaffian. -/
noncomputable def Pf {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R := ∑ π : Pairing n, term A (normal π)

/-- Alternating matrices. -/
def Alternating {I R : Type*} [CommRing R] (A : Matrix I I R) : Prop :=
  (∀ i j, A j i = -A i j) ∧ ∀ i, A i i = 0

/-- For `n = 0` the Pfaffian is `1`. -/
theorem pf_zero {R : Type*} [CommRing R] (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) :
    Pf A = 1 := by
  let π₀ : Pairing 0 := ⟨1, fun x => x.elim0⟩
  have only : (univ : Finset (Pairing 0)) = {π₀} := by
    ext π
    simp only [mem_univ, mem_singleton, true_iff]
    exact Subtype.ext (Equiv.ext fun x => x.elim0)
  have triv (σ : Perm (Fin (2 * 0))) : σ = 1 := Equiv.ext fun x => x.elim0
  rw [Pf, only, sum_singleton, term, triv (slot.symm.trans _)]
  simp

/-- Two ways to write one pairing differ by the order of the pairs and the order in each pair. -/
theorem rewriting {n : ℕ} {π : Pairing n} {c d : Word n} (hc : Writes c π) (hd : Writes d π) :
    ∃ (τ : Perm (Fin n)) (ε : Fin n → Perm (Fin 2)), ∀ k r, c (k, r) = d (τ k, ε k r) := by
  let w := c.trans d.symm
  have two (r s : Fin 2) (h : r ≠ s) (t : Fin 2) : t = r ∨ t = s := by omega
  have step (k) (h : (w (k, 0)).1 = (w (k, 1)).1 → False) : False := by
    apply h
    rcases e : w (k, 0) with ⟨l, r⟩
    have e0 : c (k, 0) = d (l, r) := by simpa [w, Equiv.symm_apply_eq] using e
    have e1 : c (k, 1) = π.1 (d (l, r)) := by rw [← hc k, e0]
    suffices ∃ s, π.1 (d (l, r)) = d (l, s) by
      obtain ⟨s, hs⟩ := this
      simp [w, e1, hs]
    fin_cases r
    · exact ⟨1, hd l⟩
    · exact ⟨0, by simp [← hd l, (π.2 _).1]⟩
  have same (k) (r : Fin 2) : (w (k, r)).1 = (w (k, 0)).1 := by
    fin_cases r
    · rfl
    · by_contra h; exact step k fun q => h q.symm
  have iτ : Function.Injective fun k => (w (k, 0)).1 := by
    intro k l h
    by_contra ne
    have a : (w (k, 0)).2 ≠ (w (k, 1)).2 := fun q => by
      have := w.injective (Prod.ext (same k 1).symm q); simp at this
    rcases two _ _ a (w (l, 0)).2 with q | q
    · exact ne (congrArg Prod.fst (w.injective (Prod.ext h q.symm)))
    · exact ne (congrArg Prod.fst (w.injective (Prod.ext ((same k 1).trans h) q.symm)))
  have iε (k) : Function.Injective fun r => (w (k, r)).2 := by
    intro r s h
    exact congrArg Prod.snd (w.injective (Prod.ext ((same k r).trans (same k s).symm) h))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp iτ),
    fun k => Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (iε k)), fun k r => ?_⟩
  have : d (w (k, r)) = c (k, r) := by simp [w]
  rw [← this]
  exact congrArg d (Prod.ext (same k r) rfl)

/-! ### Matchings as sets of edges -/

section Matchings
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M : Finset (Sym2 V)}

/-- A matching is a set of edges such that no two of them have a common end. -/
def IsMatching (G : SimpleGraph V) (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ e ∈ M, ∀ f ∈ M, ∀ v, v ∈ e → v ∈ f → e = f

/-- The vertices that a set of edges covers. -/
def covered (M : Finset (Sym2 V)) : Finset V := M.biUnion Sym2.toFinset

omit [Fintype V] in
lemma mem_covered {v : V} : v ∈ covered M ↔ ∃ e ∈ M, v ∈ e := by simp [covered]

omit [Fintype V] in
lemma card_covered (h : IsMatching G M) : #(covered M) = 2 * #M := by
  rw [covered, card_biUnion, sum_const_nat (m := 2), mul_comm]
  · intro e he
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (h.1 e he))
  · intro e he f hf ne
    refine disjoint_left.mpr fun v a b =>
      ne (h.2 e he f hf v (Sym2.mem_toFinset.mp a) (Sym2.mem_toFinset.mp b))

omit [Fintype V] in
/-- The partners of the covered vertices. -/
lemma partner (h : IsMatching G M) : ∃ p : V → V, ∀ v ∈ covered M,
    s(v, p v) ∈ M ∧ G.Adj v (p v) ∧ p v ∈ covered M ∧ p (p v) = v := by
  have ex : ∀ v, ∃ w, v ∈ covered M → s(v, w) ∈ M := by
    intro v
    by_cases hv : v ∈ covered M
    · obtain ⟨e, he, m⟩ := mem_covered.mp hv
      obtain ⟨w, rfl⟩ := m
      exact ⟨w, fun _ => he⟩
    · exact ⟨v, fun q => (hv q).elim⟩
  choose p hp using ex
  refine ⟨p, fun v hv => ?_⟩
  have m := hp v hv
  have c : p v ∈ covered M := mem_covered.mpr ⟨_, m, by simp⟩
  have a : G.Adj v (p v) := h.1 _ m
  refine ⟨m, a, c, ?_⟩
  have e := h.2 _ m _ (hp _ c) (p v) (by simp) (by simp)
  have : v ∈ s(p v, p (p v)) := by rw [← e]; simp
  rcases Sym2.mem_iff.mp this with q | q
  · exact (a.ne q).elim
  · exact q.symm

omit [Fintype V] in
/-- An involution that moves each vertex of `I` to a neighbour in `I` gives a matching. -/
lemma of_partner {I : Finset V} {p : V → V}
    (h : ∀ v ∈ I, G.Adj v (p v) ∧ p v ∈ I ∧ p (p v) = v) :
    ∃ M, IsMatching G M ∧ covered M = I := by
  refine ⟨I.image fun v => s(v, p v), ⟨?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact (h v hv).1
  · have key : ∀ v ∈ I, ∀ x, x ∈ s(v, p v) → s(v, p v) = s(x, p x) := by
      intro v hv x hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · rfl
      · rw [(h v hv).2.2, Sym2.eq_swap]
    intro e he f hf x a b
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hf
    exact (key v hv x a).trans (key w hw x b).symm
  · ext x
    rw [mem_covered]
    constructor
    · rintro ⟨e, he, hx⟩
      obtain ⟨v, hv, rfl⟩ := mem_image.mp he
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hv
      · exact (h v hv).2.1
    · exact fun hx => ⟨_, mem_image_of_mem _ hx, by simp⟩

/-- The largest number of edges of a matching. -/
noncomputable def nu (G : SimpleGraph V) : ℕ := sSup {k | ∃ M, IsMatching G M ∧ #M = k}

omit [DecidableEq V] in
lemma nu_spec (G : SimpleGraph V) : IsGreatest {k | ∃ M, IsMatching G M ∧ #M = k} (nu G) := by
  have b : BddAbove {k | ∃ M, IsMatching G M ∧ #M = k} :=
    ⟨_, fun k ⟨M, _, e⟩ => e ▸ card_le_univ M⟩
  exact ⟨Nat.sSup_mem ⟨0, ∅, by simp [IsMatching], rfl⟩ b, fun k hk => le_csSup b hk⟩

end Matchings
end Arche.Lessons.GeneralMatchings.Pfaffian
