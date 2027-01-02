import Mathlib
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow
import Arche.Lessons.Astra.ZooSymmetricGroupS41.Six
import Arche.Lessons.Permutations.SymmetricNormal

/-!
Certificates for worked solutions of exercises on `S₄` and one witness.

The points `1, …, n` of the exercises are `0, …, n-1 : Fin n`. Products of permutations are composed
rightmost first. `c[a, b, c]` is the cycle `(a b c)`.
-/

namespace Arche.Lessons.Sol.L8.B34

open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

abbrev S4 := Perm (Fin 4)

lemma mz {G : Type*} [Group G] (c x : G) (n : ℕ) (hn : c ^ n = 1) (h0 : 0 < n) :
    x ∈ zpowers c ↔ ∃ k : Fin n, c ^ (k : ℕ) = x := by
  constructor
  · rintro ⟨m, rfl⟩
    have hm : 0 ≤ m % (n : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : m % (n : ℤ) < n := Int.emod_lt_of_pos _ (by omega)
    refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, ?_⟩
    change c ^ (m % (n : ℤ)).toNat = c ^ m
    rw [← zpow_natCast, Int.toNat_of_nonneg hm, ← zpow_eq_zpow_emod' m hn]
  · rintro ⟨k, rfl⟩
    exact pow_mem (mem_zpowers c) _

lemma mem_norm_fin (c g : S4) :
    g ∈ normalizer (zpowers c : Set S4) ↔ g * c * g⁻¹ ∈ zpowers c := by
  constructor
  · intro h
    exact (mem_normalizer_iff.1 h c).1 (mem_zpowers c)
  · intro h
    have hle : zpowers (g * c * g⁻¹) ≤ zpowers c := zpowers_le.2 h
    have heq : zpowers (g * c * g⁻¹) = zpowers c := by
      refine eq_of_le_of_card_ge hle (le_of_eq ?_)
      rw [Nat.card_zpowers, Nat.card_zpowers]
      exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c).symm
    rw [mem_normalizer_iff]
    intro x
    have hm : (zpowers c).map (MulAut.conj g).toMonoidHom = zpowers c := by
      rw [MonoidHom.map_zpowers]; exact heq
    constructor
    · intro hx
      rw [← hm]; exact ⟨x, hx, rfl⟩
    · intro hx
      rw [← hm] at hx
      obtain ⟨y, hy, e⟩ := hx
      rwa [(MulAut.conj g).injective e] at hy

/-- The subgroups conjugate to `H`. -/
def conjugates (H : Subgroup S4) : Set (Subgroup S4) :=
  {K | ∃ σ : S4, K = H.map (MulAut.conj σ).toMonoidHom}

lemma conjugates_eq {m n : ℕ} (c : S4) (g : Fin m → S4) (hn : 0 < n) (hg : ∀ i, g i ^ n = 1)
    (inj : ∀ i j, (∃ k : Fin n, g j ^ (k : ℕ) = g i) → i = j)
    (into : ∀ σ : S4, ∃ i, σ * c * σ⁻¹ = g i ∨ σ * c * σ⁻¹ = (g i)⁻¹)
    (onto : ∀ i, ∃ σ : S4, σ * c * σ⁻¹ = g i) :
    conjugates (zpowers c) = Set.range (fun i => zpowers (g i)) ∧
      (conjugates (zpowers c)).ncard = m := by
  have hmap (σ : S4) : (zpowers c).map (MulAut.conj σ).toMonoidHom = zpowers (σ * c * σ⁻¹) := by
    rw [MonoidHom.map_zpowers]; rfl
  have h : conjugates (zpowers c) = Set.range (fun i => zpowers (g i)) := by
    ext K
    constructor
    · rintro ⟨σ, rfl⟩
      obtain ⟨i, e | e⟩ := into σ
      · exact ⟨i, by rw [hmap, e]⟩
      · exact ⟨i, by rw [hmap, e, zpowers_inv]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨σ, e⟩ := onto i
      exact ⟨σ, by rw [hmap, e]⟩
  refine ⟨h, ?_⟩
  rw [h, Set.ncard_range_of_injective, Nat.card_fin]
  intro i j e
  have : g i ∈ zpowers (g j) := by
    have e' : zpowers (g i) = zpowers (g j) := e
    rw [← e']; exact mem_zpowers _
  exact inj i j ((mz _ _ n (hg j) hn).1 this)

lemma cyclic_gen (H : Subgroup S4) (p : ℕ) (hp : Nat.card H = p) (hc : IsCyclic H) :
    ∃ d : S4, H = zpowers d ∧ orderOf d = p := by
  obtain ⟨d, hd⟩ := hc.exists_ofOrder_eq_natCard
  have ho : orderOf (d : S4) = p := by rw [Subgroup.orderOf_coe, hd, hp]
  refine ⟨d, ?_, ho⟩
  symm
  refine eq_of_le_of_card_ge (zpowers_le.2 d.2) (le_of_eq ?_)
  rw [Nat.card_zpowers, ho, hp]

def g3 : Fin 4 → S4 := ![c[0,1,2], c[0,1,3], c[0,2,3], c[1,2,3]]
def g4 : Fin 3 → S4 := ![c[0,1,2,3], c[0,1,3,2], c[0,2,1,3]]

/-- `x.grp.zoo.symmetric-group-s4.09.solution`. -/
theorem s409 :
    (normalizer (zpowers (c[0,1,2] : S4) : Set S4) = MulAction.stabilizer S4 (3 : Fin 4) ∧
      Nat.card (normalizer (zpowers (c[0,1,2] : S4) : Set S4)) = 6 ∧
      (conjugates (zpowers c[0,1,2])).ncard = 4 ∧
      (normalizer (zpowers (c[0,1,2] : S4) : Set S4)).index = 4 ∧
      conjugates (zpowers c[0,1,2]) = {H : Subgroup S4 | Nat.card H = 3}) ∧
    ((normalizer (zpowers (c[0,1,2,3] : S4) : Set S4) : Set S4) =
        ↑({1, c[0,1] * c[2,3], c[0,2] * c[1,3], c[0,3] * c[1,2], c[0,2], c[1,3],
          c[0,1,2,3], c[0,3,2,1]} : Finset S4) ∧
      Nat.card (normalizer (zpowers (c[0,1,2,3] : S4) : Set S4)) = 8 ∧
      (∀ σ : S4, σ ∈ normalizer (zpowers (c[0,1,2,3] : S4) : Set S4) ↔
        ({0,2} : Finset (Fin 4)).image σ = {0,2} ∨ ({0,2} : Finset (Fin 4)).image σ = {1,3}) ∧
      (conjugates (zpowers c[0,1,2,3])).ncard = 3 ∧
      (normalizer (zpowers (c[0,1,2,3] : S4) : Set S4)).index = 3 ∧
      conjugates (zpowers c[0,1,2,3]) = {H : Subgroup S4 | IsCyclic H ∧ Nat.card H = 4} ∧
      Nat.card {σ : S4 // σ * c[0,1,2,3] * σ⁻¹ = c[0,1,2,3]} = 4 ∧
      Nat.card {σ : S4 // σ * c[0,1,2,3] * σ⁻¹ = c[0,3,2,1]} = 4) := by
  have o3 : (c[0,1,2] : S4) ^ 3 = 1 := by decide
  have o4 : (c[0,1,2,3] : S4) ^ 4 = 1 := by decide
  have m3 (σ : S4) : σ ∈ normalizer (zpowers (c[0,1,2] : S4) : Set S4) ↔ σ 3 = 3 := by
    rw [mem_norm_fin, mz _ _ 3 o3 (by decide)]
    revert σ; decide +kernel
  have n3 : normalizer (zpowers (c[0,1,2] : S4) : Set S4) = MulAction.stabilizer S4 (3 : Fin 4) := by
    ext σ; rw [m3]; rfl
  have c3 : Nat.card (normalizer (zpowers (c[0,1,2] : S4) : Set S4)) = 6 := by
    rw [n3]; exact Arche.Lessons.Astra.ZooSymmetricGroupS41.Six.size 3
  have m4 (σ : S4) : σ ∈ normalizer (zpowers (c[0,1,2,3] : S4) : Set S4) ↔
      σ ∈ ({1, c[0,1] * c[2,3], c[0,2] * c[1,3], c[0,3] * c[1,2], c[0,2], c[1,3],
          c[0,1,2,3], c[0,3,2,1]} : Finset S4) := by
    rw [mem_norm_fin, mz _ _ 4 o4 (by decide)]
    revert σ; decide +kernel
  have s4 : (normalizer (zpowers (c[0,1,2,3] : S4) : Set S4) : Set S4) =
        ↑({1, c[0,1] * c[2,3], c[0,2] * c[1,3], c[0,3] * c[1,2], c[0,2], c[1,3],
          c[0,1,2,3], c[0,3,2,1]} : Finset S4) := by
    ext σ; exact m4 σ
  have c4 : Nat.card (normalizer (zpowers (c[0,1,2,3] : S4) : Set S4)) = 8 := by
    change Nat.card ((normalizer (zpowers (c[0,1,2,3] : S4) : Set S4) : Set S4)) = 8
    rw [s4, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide +kernel
  have k3 := conjugates_eq (n := 3) c[0,1,2] g3 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have k4 := conjugates_eq (n := 4) c[0,1,2,3] g4 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have total : Nat.card S4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have i3 : (normalizer (zpowers (c[0,1,2] : S4) : Set S4)).index = 4 := by
    have := (normalizer (zpowers (c[0,1,2] : S4) : Set S4)).card_mul_index
    rw [c3, total] at this; omega
  have i4 : (normalizer (zpowers (c[0,1,2,3] : S4) : Set S4)).index = 3 := by
    have := (normalizer (zpowers (c[0,1,2,3] : S4) : Set S4)).card_mul_index
    rw [c4, total] at this; omega
  have e3 : conjugates (zpowers c[0,1,2]) = {H : Subgroup S4 | Nat.card H = 3} := by
    apply Set.Subset.antisymm
    · rintro K ⟨σ, rfl⟩
      change Nat.card _ = 3
      rw [card_map_of_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective,
        Nat.card_zpowers]
      exact orderOf_eq_prime o3 (by decide)
    · intro H hH
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      obtain ⟨d, rfl, hd⟩ := cyclic_gen H 3 hH (isCyclic_of_prime_card hH)
      have h1 : d ^ 3 = 1 := by have := pow_orderOf_eq_one d; rwa [hd] at this
      have h2 : d ≠ 1 := fun e => by rw [e, orderOf_one] at hd; omega
      have : ∃ i, d = g3 i ∨ d = (g3 i)⁻¹ := by
        clear hd hH; revert d; decide +kernel
      rw [k3.1]
      obtain ⟨i, e | e⟩ := this
      · exact ⟨i, by rw [e]⟩
      · exact ⟨i, by rw [e, zpowers_inv]⟩
  have e4 : conjugates (zpowers c[0,1,2,3]) =
      {H : Subgroup S4 | IsCyclic H ∧ Nat.card H = 4} := by
    apply Set.Subset.antisymm
    · rintro K ⟨σ, rfl⟩
      have hm : (zpowers (c[0,1,2,3] : S4)).map (MulAut.conj σ).toMonoidHom =
          zpowers (σ * c[0,1,2,3] * σ⁻¹) := by rw [MonoidHom.map_zpowers]; rfl
      refine ⟨by rw [hm]; infer_instance, ?_⟩
      rw [card_map_of_injective (f := (MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective,
        Nat.card_zpowers]
      exact orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    · rintro H ⟨hc, hH⟩
      obtain ⟨d, rfl, hd⟩ := cyclic_gen H 4 hH hc
      have h1 : d ^ 4 = 1 := by have := pow_orderOf_eq_one d; rwa [hd] at this
      have h2 : d ^ 2 ≠ 1 := fun e => by
        have := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one e); omega
      have : ∃ i, d = g4 i ∨ d = (g4 i)⁻¹ := by
        clear hd hH hc; revert d; decide +kernel
      rw [k4.1]
      obtain ⟨i, e | e⟩ := this
      · exact ⟨i, by rw [e]⟩
      · exact ⟨i, by rw [e, zpowers_inv]⟩
  refine ⟨⟨n3, c3, k3.2, i3, e3⟩, s4, c4, ?_, k4.2, i4, e4,
    by rw [Nat.card_eq_fintype_card]; decide +kernel,
    by rw [Nat.card_eq_fintype_card]; decide +kernel⟩
  intro σ
  rw [m4]
  revert σ; decide +kernel

/-- `x.grp.zoo.symmetric-group-s4.10.solution`. Line `i` of A, B, C, D, E stands at place `σ i`. -/
theorem s410 :
    ((Finset.univ.filter fun σ : Perm (Fin 5) => σ 2 < σ 3 ∧ σ 4 = 4).card = 12 ∧
      (∃ σ : Perm (Fin 5), (σ 2 < σ 3 ∧ σ 4 = 4) ∧ σ 1 = 0 ∧ σ 0 = 1 ∧ σ 2 = 2 ∧ σ 3 = 3) ∧
      (∃ σ : Perm (Fin 5), (σ 2 < σ 3 ∧ σ 4 = 4) ∧ σ 0 = 0 ∧ σ 2 = 1 ∧ σ 3 = 2 ∧ σ 1 = 3)) ∧
    ((alternatingGroup (Fin 4)).index = 2 ∧ commutator S4 ≤ alternatingGroup (Fin 4)) ∧
    (∀ N : Subgroup S4, N.Normal ↔ N = ⊥ ∨ N = Arche.Lessons.CertFour.PermSmall.Shared.V ∨
      N = alternatingGroup (Fin 4) ∨ N = ⊤) ∧
    (⁅(swap 0 1 : S4), (swap 0 2 : S4)⁆ = (swap 0 1 * swap 0 2) ^ 2 ∧
      (swap 0 1 * swap 0 2 : S4) ^ 2 = c[0,1,2]) ∧
    (∀ v ∈ Arche.Lessons.CertFour.PermSmall.Shared.V, v ≠ 1 → v.cycleType = {2,2}) ∧
    commutator S4 = alternatingGroup (Fin 4) ∧
    (∀ x y : S4, sign ⁅x, y⁆ = 1) ∧
    (∀ t : S4, t.IsSwap → sign t = -1 ∧ ∀ x y : S4, ⁅x, y⁆ ≠ t) ∧
    (∀ a ∈ alternatingGroup (Fin 4), ∃ x y : S4, ⁅x, y⁆ = a) := by
  have hs (x y : S4) : sign ⁅x, y⁆ = 1 := by
    rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv,
      mul_comm (sign x) (sign y), mul_inv_cancel_right, mul_inv_cancel]
  have N := Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate
  have d := N.2.2.2.2.2
  refine ⟨?_, ⟨?_, d.le⟩, N.1, by decide, ?_, d, hs, ?_, ?_⟩
  · refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩
  · exact alternatingGroup.index_eq_two
  · intro v hv h1
    rcases (Arche.Lessons.CertFour.PermSmall.Shared.mem_V.1 hv) with h | h | h | h
    · exact absurd h h1
    all_goals rw [h]; decide
  · intro t ht
    refine ⟨ht.sign_eq, fun x y e => ?_⟩
    have := hs x y
    rw [e, ht.sign_eq] at this
    exact absurd this (by decide)
  · intro a ha
    rw [mem_alternatingGroup] at ha
    simp only [commutatorElement_def]
    revert a; decide +kernel

/-- `x.grp.zoo.symmetric-group-s4.11.solution`. -/
theorem s411 :
    Nat.card S4 = 2 ^ 3 * 3 ∧
    ((∃ H : Subgroup S4, Nat.card H = 8) ∧
      {H : Subgroup S4 | Nat.card H = 8}.ncard % 2 = 1 ∧
      {H : Subgroup S4 | Nat.card H = 8}.ncard ∣ 3) ∧
    (1 % 2 = 1 ∧ 1 ∣ 3 ∧ 3 % 2 = 1 ∧ 3 ∣ 3) ∧
    {H : Subgroup S4 | Nat.card H = 8}.ncard = 3 ∧
    (∀ H : Subgroup S4, Nat.card H = 8 → (∀ K : Subgroup S4, Nat.card K = 8 → K = H) → H.Normal) ∧
    (∀ (τ : S4) (H : Subgroup S4), Nat.card (H.map (MulAut.conj τ).toMonoidHom) = Nat.card H) ∧
    (¬ ∃ H : Subgroup S4, H.Normal ∧ Nat.card H = 8) ∧
    (∀ N : Subgroup S4, N.Normal → Nat.card N = 1 ∨ Nat.card N = 4 ∨ Nat.card N = 12 ∨
      Nat.card N = 24) ∧
    -- `P_3`, the stabiliser of the splitting `12 | 34`, with the points written `0` to `3`
    (let P : Subgroup S4 :=
        MulAction.stabilizer S4 Arche.Lessons.CertFour.PermSmall.Shared.p1
     (P : Set S4) = {1, c[0,1] * c[2,3], c[0,2] * c[1,3], c[0,3] * c[1,2], swap 0 1, swap 2 3,
        c[0,2,1,3], c[0,3,1,2]} ∧
      Nat.card P = 8 ∧ swap 0 1 ∈ P ∧
      (swap 1 2 : S4) * swap 0 1 * (swap 1 2)⁻¹ = swap 0 2 ∧ swap 0 2 ∉ P ∧ ¬ P.Normal) := by
  have total : Nat.card S4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have S := Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow.certificate
  have three := S.1
  have N := Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate
  have sizes (H : Subgroup S4) (hH : H.Normal) : Nat.card H = 1 ∨ Nat.card H = 4 ∨
      Nat.card H = 12 ∨ Nat.card H = 24 := by
    rcases (N.1 H).1 hH with h | h | h | h <;> subst h
    · exact Or.inl card_bot
    · exact Or.inr (Or.inl Arche.Lessons.CertFour.PermSmall.Shared.card_V)
    · refine Or.inr (Or.inr (Or.inl ?_))
      exact Arche.Lessons.CertFour.PermSmall.Shared.card_A4
    · exact Or.inr (Or.inr (Or.inr (card_top.trans total)))
  have ex : ∃ H : Subgroup S4, Nat.card H = 8 :=
    Set.nonempty_of_ncard_ne_zero (s := {H : Subgroup S4 | Nat.card H = 8}) (by rw [three]; decide)
  have nn : ¬ ∃ H : Subgroup S4, H.Normal ∧ Nat.card H = 8 := by
    rintro ⟨H, hn, h8⟩
    have := sizes H hn
    omega
  refine ⟨total.trans (by norm_num), ⟨ex, by rw [three], by rw [three]⟩, by decide, three,
    ?_, ?_, nn, sizes, ?_⟩
  · intro H h8 uniq
    refine ⟨fun x hx g => ?_⟩
    have e : H.map (MulAut.conj g).toMonoidHom = H :=
      uniq _ (by rw [card_map_of_injective (f := (MulAut.conj g).toMonoidHom)
        (MulAut.conj g).injective, h8])
    rw [← e]; exact ⟨x, hx, rfl⟩
  · intro τ H
    exact card_map_of_injective (f := (MulAut.conj τ).toMonoidHom) (MulAut.conj τ).injective
  · have h8 : Nat.card (Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow.P
        Arche.Lessons.CertFour.PermSmall.Shared.p1) = 8 := (S.2.1 _).2 ⟨_, rfl⟩
    have set := S.2.2.2.2.1.2
    refine ⟨?_, h8, ?_, by decide, ?_, fun hn => nn ⟨_, hn, h8⟩⟩
    · refine set.trans (Set.ext fun x => ?_)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_coe]
      revert x; decide +kernel
    · change swap 0 1 ∈ (Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow.P
        Arche.Lessons.CertFour.PermSmall.Shared.p1 : Set S4)
      rw [set]; decide
    · change swap 0 2 ∉ (Arche.Lessons.Astra.ZooSymmetricGroupS41.Sylow.P
        Arche.Lessons.CertFour.PermSmall.Shared.p1 : Set S4)
      rw [set]; decide

/-- The homomorphism from the signs to any group that sends `-1` to an involution `t`. -/
def signTo {G : Type*} [Group G] (t : G) (ht : t * t = 1) : ℤˣ →* G where
  toFun u := if u = 1 then 1 else t
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> simp [ht, show (-1 : ℤˣ) ≠ 1 by decide]

lemma signTo_neg {G : Type*} [Group G] (t : G) (ht : t * t = 1) : signTo t ht (-1) = t :=
  show (if (-1 : ℤˣ) = 1 then 1 else t) = t by rw [ite_eq_right (by decide)]

set_option synthInstance.maxSize 2000 in
lemma autS3 : ∀ a b : Perm (Fin 3), a ^ 2 = 1 → a ≠ 1 → b ^ 3 = 1 → b ≠ 1 →
    ∃ τ : Perm (Fin 3), τ * swap 0 1 * τ⁻¹ = a ∧ τ * c[0,1,2] * τ⁻¹ = b := by
  decide +kernel

/-- `x.grp.zoo.symmetric-group-s4.12.solution`. -/
theorem s412 :
    Nat.card (S4 →* Perm (Fin 3)) = 10 ∧
    Nat.card {f : S4 →* Perm (Fin 3) // Function.Surjective f} = 6 ∧
    (∀ f : S4 →* Perm (Fin 3), f.ker = Arche.Lessons.CertFour.PermSmall.Shared.V ∨
      f.ker = alternatingGroup (Fin 4) ∨ f.ker = ⊤) ∧
    (∀ f : S4 →* Perm (Fin 3), Function.Surjective f ↔
      f.ker = Arche.Lessons.CertFour.PermSmall.Shared.V) ∧
    Nat.card {f : S4 →* Perm (Fin 3) // f.ker = alternatingGroup (Fin 4)} = 3 ∧
    Nat.card {f : S4 →* Perm (Fin 3) // f.ker = ⊤} = 1 ∧
    (∀ f : S4 →* Perm (Fin 3), f.ker = alternatingGroup (Fin 4) →
      ∃ t : Perm (Fin 3), t.IsSwap ∧ ∀ g, f g = if sign g = 1 then 1 else t) ∧
    (∀ φ f : S4 →* Perm (Fin 3), Function.Surjective φ →
      φ.ker = Arche.Lessons.CertFour.PermSmall.Shared.V → Function.Surjective f →
      ∃! α : Perm (Fin 3) ≃* Perm (Fin 3), f = α.toMonoidHom.comp φ) ∧
    Nat.card (Perm (Fin 3) ≃* Perm (Fin 3)) = 6 := by
  have N := (Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate).1
  obtain ⟨q⟩ := (Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings.certificate).2.2.2.2.2.2.1
  set V := Arche.Lessons.CertFour.PermSmall.Shared.V with hV
  let ψ : S4 →* Perm (Fin 3) := q.toMonoidHom.comp (QuotientGroup.mk' V)
  have ψs : Function.Surjective ψ := q.surjective.comp (QuotientGroup.mk'_surjective V)
  have ψk : ψ.ker = V := by
    ext g
    change q (QuotientGroup.mk g) = 1 ↔ g ∈ V
    rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
  have total : Nat.card S4 = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have three : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  have kers (f : S4 →* Perm (Fin 3)) : f.ker = V ∨ f.ker = alternatingGroup (Fin 4) ∨
      f.ker = ⊤ := by
    rcases (N f.ker).1 inferInstance with h | h
    · have := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).1 h)
      omega
    · exact h
  have VA : V ≠ alternatingGroup (Fin 4) := by
    intro e
    have h1 : (c[0,1,2] : S4) ∈ alternatingGroup (Fin 4) := by
      rw [mem_alternatingGroup]; decide
    rw [← e] at h1
    exact absurd h1 (by rw [hV]; decide +kernel)
  have Vt : V ≠ ⊤ := by
    intro e
    have h1 : (swap 0 1 : S4) ∈ V := by rw [e]; trivial
    exact absurd h1 (by rw [hV]; decide +kernel)
  -- surjective exactly when the kernel is `V`
  have surj (f : S4 →* Perm (Fin 3)) : Function.Surjective f ↔ f.ker = V := by
    have key : Function.Surjective f ↔ f.ker.index = 6 := by
      rw [index_ker]
      constructor
      · intro h
        rw [f.range_eq_top_of_surjective h, card_top, three]
      · intro h
        rw [← MonoidHom.range_eq_top]
        exact eq_top_of_card_eq _ (h.trans three.symm)
    have iV : V.index = 6 := by
      have := V.card_mul_index
      rw [total, hV, Arche.Lessons.CertFour.PermSmall.Shared.card_V, ← hV] at this
      omega
    rw [key]
    constructor
    · intro h
      rcases kers f with e | e | e
      · exact e
      · rw [e, alternatingGroup.index_eq_two] at h; omega
      · rw [e, index_top] at h; omega
    · intro h; rw [h, iV]
  -- the homomorphisms with kernel `V`
  have gens : closure ({swap 0 1, c[0,1,2]} : Set (Perm (Fin 3))) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have : ∀ g : Perm (Fin 3), g = 1 ∨ g = swap 0 1 ∨ g = c[0,1,2] ∨
        g = c[0,1,2] * c[0,1,2] ∨ g = swap 0 1 * c[0,1,2] ∨ g = c[0,1,2] * swap 0 1 := by
      decide +kernel
    have h1 : (swap 0 1 : Perm (Fin 3)) ∈ closure ({swap 0 1, c[0,1,2]} : Set (Perm (Fin 3))) :=
      subset_closure (Or.inl rfl)
    have h2 : (c[0,1,2] : Perm (Fin 3)) ∈ closure ({swap 0 1, c[0,1,2]} : Set (Perm (Fin 3))) :=
      subset_closure (Or.inr rfl)
    rcases this g with e | e | e | e | e | e <;> rw [e]
    exacts [one_mem _, h1, h2, mul_mem h2 h2, mul_mem h1 h2, mul_mem h2 h1]
  have aut (α : Perm (Fin 3) →* Perm (Fin 3)) (hα : Function.Injective α) :
      ∃ τ : Perm (Fin 3), α = (MulAut.conj τ).toMonoidHom := by
    have o (x : Perm (Fin 3)) (n : ℕ) (hx : x ^ n = 1) (hx1 : x ≠ 1) : α x ^ n = 1 ∧ α x ≠ 1 :=
      ⟨by rw [← map_pow, hx, map_one], fun e => hx1 (hα (e.trans (map_one α).symm))⟩
    have a := o (swap 0 1) 2 (by decide) (by decide)
    have b := o c[0,1,2] 3 (by decide) (by decide)
    obtain ⟨τ, h1, h2⟩ := autS3 _ _ a.1 a.2 b.1 b.2
    refine ⟨τ, MonoidHom.eq_of_eqOn_dense gens ?_⟩
    rintro x (rfl | rfl)
    exacts [h1.symm, h2.symm]
  have conj_inj : ∀ τ τ' : Perm (Fin 3), (∀ x, τ * x * τ⁻¹ = τ' * x * τ'⁻¹) → τ = τ' := by
    decide +kernel
  let F : Perm (Fin 3) → {f : S4 →* Perm (Fin 3) // Function.Surjective f} := fun τ =>
    ⟨(MulAut.conj τ).toMonoidHom.comp ψ, (MulAut.conj τ).surjective.comp ψs⟩
  have Fbij : Function.Bijective F := by
    constructor
    · intro τ τ' e
      refine conj_inj τ τ' fun x => ?_
      obtain ⟨g, rfl⟩ := ψs x
      exact DFunLike.congr_fun (congrArg Subtype.val e) g
    · rintro ⟨f, hf⟩
      have fk := (surj f).1 hf
      let fbar : S4 ⧸ V →* Perm (Fin 3) := QuotientGroup.lift V f (le_of_eq fk.symm)
      let α : Perm (Fin 3) →* Perm (Fin 3) := fbar.comp q.symm.toMonoidHom
      have αf (g : S4) : α (ψ g) = f g := by
        change fbar (q.symm (q (QuotientGroup.mk g))) = f g
        rw [q.symm_apply_apply]; rfl
      have αs : Function.Surjective α := fun y => by
        obtain ⟨g, rfl⟩ := hf y
        exact ⟨ψ g, αf g⟩
      obtain ⟨τ, hτ⟩ := aut α (Finite.injective_iff_surjective.2 αs)
      refine ⟨τ, Subtype.ext (MonoidHom.ext fun g => ?_)⟩
      change (MulAut.conj τ).toMonoidHom (ψ g) = f g
      rw [← hτ, αf]
  have six : Nat.card {f : S4 →* Perm (Fin 3) // Function.Surjective f} = 6 := by
    rw [← Nat.card_congr (Equiv.ofBijective F Fbij), three]
  -- the homomorphisms with kernel `A₄` or `S₄`
  have sq (t : Perm (Fin 3)) (ht : t ^ 2 = 1) : t * t = 1 := by rw [← pow_two]; exact ht
  let H : Unit ⊕ {t : Perm (Fin 3) // t ^ 2 = 1 ∧ t ≠ 1} → {f : S4 →* Perm (Fin 3) //
      ¬ Function.Surjective f} := Sum.elim
    (fun _ => ⟨1, fun h => by
      obtain ⟨g, hg⟩ := h (swap 0 1)
      exact absurd hg.symm (show (swap 0 1 : Perm (Fin 3)) ≠ 1 by decide)⟩)
    (fun t => ⟨(signTo t.1 (sq _ t.2.1)).comp sign, fun h => by
      have im : ∀ g : S4, (signTo t.1 (sq _ t.2.1)).comp sign g = 1 ∨
          (signTo t.1 (sq _ t.2.1)).comp sign g = t.1 := by
        intro g
        change (if sign g = 1 then 1 else t.1) = 1 ∨ (if sign g = 1 then 1 else t.1) = t.1
        split <;> simp
      have : ∀ t : Perm (Fin 3), ∃ y : Perm (Fin 3), y ≠ 1 ∧ y ≠ t := by decide +kernel
      obtain ⟨y, y1, yt⟩ := this t.1
      obtain ⟨g, hg⟩ := h y
      rcases im g with e | e
      · exact y1 (hg.symm.trans e)
      · exact yt (hg.symm.trans e)⟩)
  have odd1 : sign (swap 0 1 : S4) = -1 := sign_swap (by decide)
  have val (t : Perm (Fin 3)) (ht) : (signTo t ht).comp sign (swap 0 1 : S4) = t := by
    rw [MonoidHom.comp_apply, odd1, signTo_neg]
  have Hbij : Function.Bijective H := by
    constructor
    · rintro (⟨⟩ | t) (⟨⟩ | t') e
      · rfl
      · have := DFunLike.congr_fun (congrArg Subtype.val e) (swap 0 1)
        exact absurd (this.trans (val t'.1 _)).symm t'.2.2
      · have := DFunLike.congr_fun (congrArg Subtype.val e) (swap 0 1)
        exact absurd ((val t.1 _).symm.trans this) t.2.2
      · have := DFunLike.congr_fun (congrArg Subtype.val e) (swap 0 1)
        exact congrArg Sum.inr (Subtype.ext
          ((val t.1 _).symm.trans (this.trans (val t'.1 _))))
    · rintro ⟨f, hf⟩
      rcases kers f with e | e | e
      · exact absurd ((surj f).2 e) hf
      · have t2 : f (swap 0 1) ^ 2 = 1 := by
          rw [← map_pow, show (swap 0 1 : S4) ^ 2 = 1 by decide, map_one]
        have t1 : f (swap 0 1) ≠ 1 := by
          intro h
          have : (swap 0 1 : S4) ∈ f.ker := h
          rw [e, mem_alternatingGroup, odd1] at this
          exact absurd this (by decide)
        refine ⟨Sum.inr ⟨_, t2, t1⟩, Subtype.ext (MonoidHom.ext fun g => ?_)⟩
        change (if sign g = 1 then 1 else f (swap 0 1)) = f g
        split
        case isTrue h =>
          have : g ∈ f.ker := by rw [e]; exact h
          exact this.symm
        case isFalse h =>
          have hg : sign g = -1 := (Int.units_eq_one_or _).resolve_left h
          have : g * swap 0 1 ∈ f.ker := by
            rw [e, mem_alternatingGroup, map_mul, hg, odd1]; decide
          have h2 : f g * f (swap 0 1) = 1 := by rw [← map_mul]; exact this
          have h3 : f (swap 0 1) * f (swap 0 1) = 1 := by rw [← pow_two]; exact t2
          exact mul_right_cancel (h3.trans h2.symm)
      · refine ⟨Sum.inl (), Subtype.ext (MonoidHom.ext fun g => ?_)⟩
        have : g ∈ f.ker := by rw [e]; trivial
        exact this.symm
  have four : Nat.card {f : S4 →* Perm (Fin 3) // ¬ Function.Surjective f} = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective H Hbij), Nat.card_sum]
    have : Nat.card {t : Perm (Fin 3) // t ^ 2 = 1 ∧ t ≠ 1} = 3 := by
      rw [Nat.card_eq_fintype_card]; decide +kernel
    rw [this, Nat.card_unique]
  have fin : Finite (S4 →* Perm (Fin 3)) := Finite.of_injective _ DFunLike.coe_injective
  classical
  have ten : Nat.card (S4 →* Perm (Fin 3)) = 10 := by
    rw [← Nat.card_congr (Equiv.sumCompl fun f : S4 →* Perm (Fin 3) => Function.Surjective f),
      Nat.card_sum, six, four]
  have top1 : Nat.card {f : S4 →* Perm (Fin 3) // f.ker = ⊤} = 1 := by
    have : Unique {f : S4 →* Perm (Fin 3) // f.ker = ⊤} :=
      { default := ⟨1, eq_top_iff.2 fun _ _ => rfl⟩
        uniq := fun f => Subtype.ext (MonoidHom.ext fun g =>
          MonoidHom.mem_ker.1 (by rw [f.2]; trivial)) }
    exact Nat.card_unique
  have At : alternatingGroup (Fin 4) ≠ ⊤ := by
    intro e
    have h1 : (swap 0 1 : S4) ∈ alternatingGroup (Fin 4) := by rw [e]; trivial
    rw [mem_alternatingGroup, odd1] at h1
    exact absurd h1 (by decide)
  have three3 : Nat.card {f : S4 →* Perm (Fin 3) // f.ker = alternatingGroup (Fin 4)} = 3 := by
    have split : {f : S4 →* Perm (Fin 3) // ¬ Function.Surjective f} ≃
        {f : S4 →* Perm (Fin 3) // f.ker = alternatingGroup (Fin 4)} ⊕
          {f : S4 →* Perm (Fin 3) // f.ker = ⊤} :=
      (Equiv.subtypeEquivRight (q := fun f => f.ker = alternatingGroup (Fin 4) ∨ f.ker = ⊤)
        fun f => by
          rw [surj]
          constructor
          · exact fun h => (kers f).resolve_left h
          · rintro (h | h) e
            · exact VA (e.symm.trans h)
            · exact Vt (e.symm.trans h)).trans
        (subtypeOrEquiv _ _ (by
          rw [Pi.disjoint_iff]
          intro f
          rw [Prop.disjoint_iff]
          rcases Classical.em (f.ker = alternatingGroup (Fin 4)) with h | h
          all_goals exact fun ⟨a, b⟩ => At (a.symm.trans b)))
    have := Nat.card_congr split
    rw [four, Nat.card_sum, top1] at this
    omega
  have sign3 (f : S4 →* Perm (Fin 3)) (e : f.ker = alternatingGroup (Fin 4)) :
      ∃ t : Perm (Fin 3), t.IsSwap ∧ ∀ g, f g = if sign g = 1 then 1 else t := by
    have t2 : f (swap 0 1) ^ 2 = 1 := by
      rw [← map_pow, show (swap 0 1 : S4) ^ 2 = 1 by decide, map_one]
    have t1 : f (swap 0 1) ≠ 1 := by
      intro h
      have : (swap 0 1 : S4) ∈ f.ker := h
      rw [e, mem_alternatingGroup, odd1] at this
      exact absurd this (by decide)
    have sw : ∀ t : Perm (Fin 3), t ^ 2 = 1 → t ≠ 1 → ∃ a b, a ≠ b ∧ t = swap a b := by
      decide +kernel
    refine ⟨f (swap 0 1), sw _ t2 t1, fun g => ?_⟩
    split
    case isTrue h =>
      have : g ∈ f.ker := by rw [e]; exact h
      exact this
    case isFalse h =>
      have hg : sign g = -1 := (Int.units_eq_one_or _).resolve_left h
      have : g * swap 0 1 ∈ f.ker := by
        rw [e, mem_alternatingGroup, map_mul, hg, odd1]; decide
      have h2 : f g * f (swap 0 1) = 1 := by rw [← map_mul]; exact this
      have h3 : f (swap 0 1) * f (swap 0 1) = 1 := by rw [← pow_two]; exact t2
      exact mul_right_cancel (h2.trans h3.symm)
  have through (φ f : S4 →* Perm (Fin 3)) (φs : Function.Surjective φ) (φk : φ.ker = V)
      (fs : Function.Surjective f) :
      ∃! α : Perm (Fin 3) ≃* Perm (Fin 3), f = α.toMonoidHom.comp φ := by
    have fk := (surj f).1 fs
    let e1 := (QuotientGroup.quotientMulEquivOfEq φk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ φs)
    let e2 := (QuotientGroup.quotientMulEquivOfEq fk.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective f fs)
    have h : f = (e1.symm.trans e2).toMonoidHom.comp φ := by
      refine MonoidHom.ext fun g => ?_
      change f g = e2 (e1.symm (φ g))
      rw [show φ g = e1 (QuotientGroup.mk g) from rfl, e1.symm_apply_apply]; rfl
    refine ⟨e1.symm.trans e2, h, fun β hβ => ?_⟩
    refine MulEquiv.ext fun y => ?_
    obtain ⟨g, rfl⟩ := φs y
    exact (DFunLike.congr_fun hβ g).symm.trans (DFunLike.congr_fun h g)
  have auts : Nat.card (Perm (Fin 3) ≃* Perm (Fin 3)) = 6 := by
    let G : (Perm (Fin 3) ≃* Perm (Fin 3)) → {f : S4 →* Perm (Fin 3) // Function.Surjective f} :=
      fun α => ⟨α.toMonoidHom.comp ψ, α.surjective.comp ψs⟩
    have : Function.Bijective G := by
      constructor
      · intro α β e
        refine MulEquiv.ext fun y => ?_
        obtain ⟨g, rfl⟩ := ψs y
        exact DFunLike.congr_fun (congrArg Subtype.val e) g
      · rintro ⟨f, hf⟩
        obtain ⟨α, hα, _⟩ := through ψ f ψs ψk hf
        exact ⟨α, Subtype.ext hα.symm⟩
    rw [Nat.card_congr (Equiv.ofBijective G this), six]
  exact ⟨ten, six, kers, surj, three3, top1, sign3, through, auts⟩

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

/-- `x.grp.zoo.symmetric-group-s4.13.solution`. -/
theorem s413 :
    Nat.card SL = 24 ∧ Nat.card S4 = 24 ∧
    Nat.card {g : S4 // orderOf g = 2} = 9 ∧
    (∀ A : SL, orderOf A = 2 ↔ A = -1) ∧
    Nat.card {g : S4 // orderOf g = 3} = 8 ∧ Nat.card {A : SL // orderOf A = 3} = 8 ∧
    (∀ A : SL, A ∈ center SL ↔ A = 1 ∨ A = -1) ∧ center S4 = ⊥ ∧
    ¬ Nonempty (SL ≃* S4) := by
  have o2 {G : Type} [Group G] (g : G) : orderOf g = 2 ↔ g ^ 2 = 1 ∧ g ≠ 1 :=
    orderOf_eq_prime_iff
  have o3 {G : Type} [Group G] (g : G) : orderOf g = 3 ↔ g ^ 3 = 1 ∧ g ≠ 1 :=
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    orderOf_eq_prime_iff
  have inv : ∀ A : SL, A ^ 2 = 1 → A = 1 ∨ A = -1 := by decide +kernel
  have neg : (-1 : SL) ^ 2 = 1 ∧ (-1 : SL) ≠ 1 := by decide +kernel
  have sl (A : SL) : orderOf A = 2 ↔ A = -1 := by
    rw [o2]
    constructor
    · rintro ⟨h, h1⟩; exact (inv A h).resolve_left h1
    · rintro rfl; exact neg
  have nine : Nat.card {g : S4 // orderOf g = 2} = 9 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : S4 => o2 g), Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨?_, ?_, nine, sl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide +kernel
  · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : S4 => o3 g), Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_congr (Equiv.subtypeEquivRight fun g : SL => o3 g), Nat.card_eq_fintype_card]
    decide +kernel
  · intro A
    rw [mem_center_iff]
    revert A
    decide +kernel
  · rw [eq_bot_iff]
    intro g hg
    rw [mem_center_iff] at hg
    rw [mem_bot]
    revert g
    decide +kernel
  · rintro ⟨e⟩
    have h1 : Nat.card {A : SL // orderOf A = 2} = Nat.card {g : S4 // orderOf g = 2} :=
      Nat.card_congr (e.toEquiv.subtypeEquiv fun A => by
        change orderOf A = 2 ↔ orderOf (e A) = 2
        rw [e.orderOf_eq])
    have h2 : Nat.card {A : SL // orderOf A = 2} = 1 := by
      rw [Nat.card_congr (Equiv.subtypeEquivRight sl), Nat.card_unique]
    omega

/-- `x.grp.zoo.symmetric-group-s4.14.solution`. -/
theorem s414 :
    (∀ H : Subgroup S4, H.index = 2 ↔ H = alternatingGroup (Fin 4)) ∧
    Nat.card {c : S4 // c.IsThreeCycle} = 8 := by
  refine ⟨fun H => ⟨fun h => ?_, fun h => h ▸ alternatingGroup.index_eq_two⟩, ?_⟩
  · have hn : H.Normal := normal_of_index_eq_two h
    have sq (g : S4) : g * g ∈ H := mul_self_mem_of_index_two h g
    have le : alternatingGroup (Fin 4) ≤ H := by
      rw [← closure_three_cycles_eq_alternating, closure_le]
      intro c hc
      have h3 : c ^ 3 = 1 := by rw [← hc.orderOf]; exact pow_orderOf_eq_one c
      have : (c * c) * (c * c) = c := by
        calc (c * c) * (c * c) = c ^ 3 * c := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = c := by rw [h3, one_mul]
      rw [SetLike.mem_coe, ← this]
      exact sq (c * c)
    symm
    refine eq_of_le_of_card_ge le (le_of_eq ?_)
    have total : Nat.card S4 = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    have a : Nat.card H * 2 = 24 := by rw [← total, ← h]; exact H.card_mul_index
    have b : Nat.card (alternatingGroup (Fin 4)) * 2 = 24 := by
      rw [← total, ← alternatingGroup.index_eq_two (α := Fin 4)]
      exact (alternatingGroup (Fin 4)).card_mul_index
    exact Nat.eq_of_mul_eq_mul_right two_pos (a.trans b.symm)
  · have e (c : S4) : c.IsThreeCycle ↔ c ^ 3 = 1 ∧ c ≠ 1 := by
      have : ∀ c : S4, c.supportFinset.card = 3 ↔ c ^ 3 = 1 ∧ c ≠ 1 := by decide +kernel
      rw [← card_supportFinset_eq_three_iff, this]
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card]
    decide +kernel

/-- The sign, followed by the swap of two points. -/
def signAction (n : ℕ) : Perm (Fin n) →* Perm (Fin 2) :=
  (signTo (swap 0 1 : Perm (Fin 2)) (by decide)).comp sign

lemma big (n : ℕ) (hn : 5 ≤ n) (X : Type*) [Finite X] (hX : Nat.card X < n)
    (θ : Perm (Fin n) →* Perm X) :
    alternatingGroup (Fin n) ≤ θ.ker ∧ Nat.card θ.range ≤ 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  have le : alternatingGroup (Fin n) ≤ θ.ker := by
    rcases (Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive hn θ.ker).1
      inferInstance with h | h | h
    · exfalso
      have inj := (MonoidHom.ker_eq_bot_iff θ).1 h
      have le := Nat.card_le_card_of_injective θ inj
      rw [Nat.card_perm, Nat.card_perm, Nat.card_fin] at le
      have := (Nat.factorial_lt (n := Nat.card X) (m := n) (by
        have : Nat.card X ≠ 0 ∨ Nat.card X = 0 := by omega
        rcases this with h0 | h0
        · omega
        · rw [h0, Nat.factorial_zero] at le
          have := Nat.self_le_factorial n
          omega)).2 hX
      omega
    · exact h.ge
    · rw [h]; exact le_top
  refine ⟨le, ?_⟩
  rw [← index_ker]
  have := index_dvd_of_le le
  rw [alternatingGroup.index_eq_two] at this
  exact Nat.le_of_dvd two_pos this

lemma small (n : ℕ) (hn : n ≠ 4) (m : ℕ) (hm : m < n) (θ : Perm (Fin n) →* Perm (Fin m)) :
    alternatingGroup (Fin n) ≤ θ.ker := by
  by_cases h5 : 5 ≤ n
  · exact (big n h5 (Fin m) (by rwa [Nat.card_fin]) θ).1
  · have h3 : n ≤ 3 := by omega
    intro g hg
    have g3 : g ^ 3 = 1 := by
      have : ∀ k < 4, ∀ g : Perm (Fin k), sign g = 1 → g ^ 3 = 1 := by decide +kernel
      exact this n (by omega) g (mem_alternatingGroup.1 hg)
    have two : ∀ k < 3, ∀ x : Perm (Fin k), x ^ 3 = 1 → x = 1 := by decide +kernel
    exact two m (by omega) (θ g) (by rw [← map_pow, g3, map_one])

/-- The partitions of the six points into `r` blocks of `k` points. -/
def Spl (k r : ℕ) : Finset (Finset (Finset (Fin 6))) :=
  (Finset.powersetCard r (Finset.powersetCard k Finset.univ)).filter fun P => P.sup id = Finset.univ

def act (g : Perm (Fin 6)) (P : Finset (Finset (Fin 6))) : Finset (Finset (Fin 6)) :=
  P.image fun s => s.image g

lemma act_one (P) : act 1 P = P := by
  simp [act]

lemma act_mul (g h P) : act (g * h) P = act g (act h P) := by
  simp [act, Finset.image_image, Function.comp_def]

lemma act_mem {k r : ℕ} (g : Perm (Fin 6)) {P} (hP : P ∈ Spl k r) : act g P ∈ Spl k r := by
  rw [Spl, Finset.mem_filter, Finset.mem_powersetCard] at hP ⊢
  obtain ⟨⟨sub, card⟩, cover⟩ := hP
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    have := (Finset.mem_powersetCard.1 (sub hs)).2
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_image_of_injective _ g.injective, this]⟩
  · rw [act, Finset.card_image_of_injective _ (Finset.image_injective g.injective), card]
  · rw [Finset.eq_univ_iff_forall]
    intro x
    have : g⁻¹ x ∈ P.sup id := by rw [cover]; exact Finset.mem_univ _
    obtain ⟨s, hs, hx⟩ := Finset.mem_sup.1 this
    exact Finset.mem_sup.2 ⟨s.image g, Finset.mem_image_of_mem _ hs,
      Finset.mem_image.2 ⟨_, hx, g.apply_symm_apply x⟩⟩

lemma spl_disjoint (k r : ℕ) (h6 : k * r = 6) : ∀ P ∈ Spl k r,
    (P : Set (Finset (Fin 6))).PairwiseDisjoint id := by
  intro P hP s hs t ht ne
  rw [Spl, Finset.mem_filter, Finset.mem_powersetCard] at hP
  obtain ⟨⟨sub, card⟩, cover⟩ := hP
  have sz (u : Finset (Fin 6)) (hu : u ∈ P) : u.card = k :=
    (Finset.mem_powersetCard.1 (sub hu)).2
  change Disjoint s t
  rw [Finset.disjoint_left]
  intro x hxs hxt
  have hs' : s ∈ P := hs
  have le : ((P.erase s).biUnion id).card ≤ (P.erase s).card * k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun u hu => (sz u (Finset.mem_of_mem_erase hu)).le
  have all : s ∪ (P.erase s).biUnion id = Finset.univ := by
    rw [← cover, Finset.sup_eq_biUnion]
    conv_rhs => rw [← Finset.insert_erase hs']
    rw [Finset.biUnion_insert]; rfl
  have mem : x ∈ s ∩ (P.erase s).biUnion id :=
    Finset.mem_inter.2 ⟨hxs, Finset.mem_biUnion.2 ⟨t, Finset.mem_erase.2 ⟨ne.symm, ht⟩, hxt⟩⟩
  have pos := Finset.card_pos.2 ⟨x, mem⟩
  have u := Finset.card_union_add_card_inter s ((P.erase s).biUnion id)
  rw [all, Finset.card_univ, Fintype.card_fin, sz s hs'] at u
  rw [Finset.card_erase_of_mem hs', card] at le
  have rpos : 0 < r := by rw [← card]; exact Finset.card_pos.2 ⟨s, hs'⟩
  have : (r - 1) * k + k = 6 := by
    rw [← h6, mul_comm k r, ← Nat.succ_mul]; congr 1; omega
  omega

def θ (k r : ℕ) : Perm (Fin 6) →* Perm (Spl k r) where
  toFun g :=
    { toFun := fun P => ⟨act g P.1, act_mem g P.2⟩
      invFun := fun P => ⟨act g⁻¹ P.1, act_mem g⁻¹ P.2⟩
      left_inv := fun P => Subtype.ext (by
        change act g⁻¹ (act g P.1) = P.1
        rw [← act_mul, inv_mul_cancel, act_one])
      right_inv := fun P => Subtype.ext (by
        change act g (act g⁻¹ P.1) = P.1
        rw [← act_mul, mul_inv_cancel, act_one]) }
  map_one' := Equiv.ext fun P => Subtype.ext (act_one P.1)
  map_mul' g h := Equiv.ext fun P => Subtype.ext (act_mul g h P.1)

lemma faithful (k r : ℕ) (P : Finset (Finset (Fin 6))) (hP : P ∈ Spl k r)
    (move : act c[0,1,2] P ≠ P) : Function.Injective (θ k r) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  have no : (c[0,1,2] : Perm (Fin 6)) ∉ (θ k r).ker := by
    intro h
    have := DFunLike.congr_fun (MonoidHom.mem_ker.1 h) ⟨P, hP⟩
    exact move (congrArg Subtype.val this)
  rcases (Arche.Lessons.Permutations.SymmetricNormal.normalSubgroupsFromFive (by omega : 5 ≤ 6)
    (θ k r).ker).1 inferInstance with h | h | h
  · exact h
  · exact absurd (by rw [h, mem_alternatingGroup]; decide) no
  · exact absurd (by rw [h]; trivial) no

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- `x.grp.zoo.symmetric-group-s4.15.solution`. -/
theorem s415 :
    -- (a)
    (∀ n, 5 ≤ n → ∀ (X : Type) [Finite X], Nat.card X < n → ∀ ρ : Perm (Fin n) →* Perm X,
      alternatingGroup (Fin n) ≤ ρ.ker ∧ Nat.card ρ.range ≤ 2) ∧
    (∀ n, 5 ≤ n →
      Nat.card (1 : Perm (Fin n) →* Perm (Fin 2)).range = 1 ∧
      Nat.card (signAction n).range = 2 ∧ (signAction n).ker = alternatingGroup (Fin n) ∧
      Nat.card (Perm (Fin n) ⧸ alternatingGroup (Fin n)) = 2 ∧
      (∀ (g : Perm (Fin n)) (q : Perm (Fin n) ⧸ alternatingGroup (Fin n)),
        g • q = q ↔ g ∈ alternatingGroup (Fin n))) ∧
    -- (b)
    (∀ n, (∀ m < n, ∀ ρ : Perm (Fin n) →* Perm (Fin m), alternatingGroup (Fin n) ≤ ρ.ker) ↔
      n ≠ 4) ∧
    ((Arche.Lessons.CertFour.PermSmall.Shared.V).Normal ∧
      Arche.Lessons.CertFour.PermSmall.Shared.V ≠ ⊥ ∧
      Arche.Lessons.CertFour.PermSmall.Shared.V ≠ alternatingGroup (Fin 4) ∧
      Arche.Lessons.CertFour.PermSmall.Shared.V ≠ ⊤ ∧
      (∃ e : S4 ⧸ Arche.Lessons.CertFour.PermSmall.Shared.V →* Perm (Fin 3),
        Function.Bijective e)) ∧
    (∀ N : Subgroup (Perm (Fin 3)), N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
    (∀ n ≤ 2, ∀ (X : Type) [Finite X], Nat.card X < n → ∀ ρ : Perm (Fin n) →* Perm X, ρ = 1) ∧
    (∀ n, (∃ m < n, 3 ≤ m ∧ ∃ f : Perm (Fin n) →* Perm (Fin m), Function.Surjective f) ↔
      n = 4) ∧
    -- (c)
    ((Spl 2 3).card = 15 ∧ (Spl 3 2).card = 10 ∧
      (∀ P ∈ Spl 2 3, (P : Set (Finset (Fin 6))).PairwiseDisjoint id) ∧
      (∀ P ∈ Spl 3 2, (P : Set (Finset (Fin 6))).PairwiseDisjoint id) ∧
      (∀ g P, ((θ 2 3 g P : Spl 2 3) : Finset (Finset (Fin 6))) = P.1.image fun s => s.image g) ∧
      (∀ g P, ((θ 3 2 g P : Spl 3 2) : Finset (Finset (Fin 6))) = P.1.image fun s => s.image g) ∧
      act c[0,1,2] {{0,1},{2,3},{4,5}} = {{1,2},{0,3},{4,5}} ∧
      act c[0,1,2] {{0,1,3},{2,4,5}} = {{1,2,3},{0,4,5}} ∧
      (θ 2 3).ker = ⊥ ∧ (θ 3 2).ker = ⊥) := by
  have N := Arche.Lessons.Astra.ZooSymmetricGroupS41.Normal.certificate
  obtain ⟨q⟩ := (Arche.Lessons.Astra.ZooSymmetricGroupS41.Pairings.certificate).2.2.2.2.2.2.1
  set V := Arche.Lessons.CertFour.PermSmall.Shared.V with hV
  let ψ : S4 →* Perm (Fin 3) := q.toMonoidHom.comp (QuotientGroup.mk' V)
  have ψs : Function.Surjective ψ := q.surjective.comp (QuotientGroup.mk'_surjective V)
  have ψk : ψ.ker = V := by
    ext g
    change q (QuotientGroup.mk g) = 1 ↔ g ∈ V
    rw [EmbeddingLike.map_eq_one_iff, QuotientGroup.eq_one_iff]
  have Vb : V ≠ ⊥ := by
    intro e
    have := Arche.Lessons.CertFour.PermSmall.Shared.card_V
    rw [← hV, e, card_bot] at this
    omega
  have VA : V ≠ alternatingGroup (Fin 4) := by
    intro e
    have h1 : (c[0,1,2] : S4) ∈ alternatingGroup (Fin 4) := by
      rw [mem_alternatingGroup]; decide
    rw [← e] at h1
    exact absurd h1 (by rw [hV]; decide +kernel)
  have Vt : V ≠ ⊤ := by
    intro e
    have h1 : (swap 0 1 : S4) ∈ V := by rw [e]; trivial
    exact absurd h1 (by rw [hV]; decide +kernel)
  have fail : ¬ alternatingGroup (Fin 4) ≤ ψ.ker := by
    rw [ψk]
    intro h
    have h1 : (c[0,1,2] : S4) ∈ alternatingGroup (Fin 4) := by
      rw [mem_alternatingGroup]; decide
    exact absurd (h h1) (by rw [hV]; decide +kernel)
  have a2 (n : ℕ) (hn : 5 ≤ n) : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
  refine ⟨fun n hn X _ hX ρ => big n hn X hX ρ, ?_, ?_,
    ⟨inferInstance, Vb, VA, Vt, q.toMonoidHom, q.bijective⟩, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have := a2 n hn
    have ks : (signAction n).ker = alternatingGroup (Fin n) := by
      ext g
      rw [mem_alternatingGroup]
      change (if sign g = 1 then 1 else swap 0 1) = (1 : Perm (Fin 2)) ↔ sign g = 1
      split
      · simp [*]
      · simp [*, show (swap 0 1 : Perm (Fin 2)) ≠ 1 by decide]
    refine ⟨?_, ?_, ks, alternatingGroup.index_eq_two, fun g x => ?_⟩
    · rw [← index_ker, show (1 : Perm (Fin n) →* Perm (Fin 2)).ker = ⊤ from
        eq_top_iff.2 fun _ _ => rfl, index_top]
    · rw [← index_ker, ks, alternatingGroup.index_eq_two]
    · obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
      rw [show g • (QuotientGroup.mk h : Perm (Fin n) ⧸ alternatingGroup (Fin n)) =
        QuotientGroup.mk (g * h) from rfl, QuotientGroup.eq, mem_alternatingGroup,
        mem_alternatingGroup, map_mul, map_inv, map_mul, mul_inv_rev, mul_right_comm,
        inv_mul_cancel, one_mul, inv_eq_one]
  · intro n
    constructor
    · rintro h rfl
      exact fail (h 3 (by omega) ψ)
    · intro hn m hm ρ
      exact small n hn m hm ρ
  · intro M
    constructor
    · intro hM
      by_cases h : M ≤ alternatingGroup (Fin 3)
      · have c3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
          rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
        have d := card_dvd_of_le h
        rw [c3] at d
        rcases (Nat.dvd_prime Nat.prime_three).1 d with e | e
        · exact Or.inl (card_eq_one.1 e)
        · exact Or.inr (Or.inl (eq_of_le_of_card_ge h (by omega)))
      · obtain ⟨t, ht, hs⟩ := Set.not_subset.1 h
        have odd : sign t = -1 := (Int.units_eq_one_or _).resolve_left
          fun e => hs (mem_alternatingGroup.2 e)
        have all : ∀ t : Perm (Fin 3), sign t = -1 → ∀ g : Perm (Fin 3),
            ∃ a b : Perm (Fin 3), g = 1 ∨ g = a * t * a⁻¹ ∨
              g = (a * t * a⁻¹) * (b * t * b⁻¹) := by decide +kernel
        refine Or.inr (Or.inr (eq_top_iff.2 fun g _ => ?_))
        obtain ⟨a, b, e | e | e⟩ := all t odd g <;> rw [e]
        exacts [one_mem _, hM.conj_mem t ht a,
          mul_mem (hM.conj_mem t ht a) (hM.conj_mem t ht b)]
    · rintro (rfl | rfl | rfl) <;> infer_instance
  · intro n hn X _ hX ρ
    have : Subsingleton X := Finite.card_le_one_iff_subsingleton.1 (by omega)
    exact MonoidHom.ext fun g => Equiv.ext fun x => Subsingleton.elim _ _
  · intro n
    constructor
    · rintro ⟨m, hm, h3, f, fs⟩
      by_contra hn
      have le := small n hn m hm f
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 (by omega)
      have d := index_dvd_of_le le
      rw [alternatingGroup.index_eq_two, index_ker, f.range_eq_top_of_surjective fs, card_top,
        Nat.card_perm, Nat.card_fin] at d
      have h6 : 6 ≤ m.factorial := Nat.factorial_le h3
      have := Nat.le_of_dvd two_pos d
      omega
    · rintro rfl
      exact ⟨3, by omega, le_rfl, ψ, ψs⟩
  · refine ⟨by decide +kernel, by decide +kernel, spl_disjoint 2 3 rfl, spl_disjoint 3 2 rfl,
      fun _ _ => rfl, fun _ _ => rfl, by decide +kernel, by decide +kernel, ?_, ?_⟩
    · exact (MonoidHom.ker_eq_bot_iff _).2
        (faithful 2 3 {{0,1},{2,3},{4,5}} (by decide +kernel) (by decide +kernel))
    · exact (MonoidHom.ker_eq_bot_iff _).2
        (faithful 3 2 {{0,1,3},{2,4,5}} (by decide +kernel) (by decide +kernel))

/-- `tech.abelianise.false-same-image-means-conjugate.witness`. -/
theorem abelianiseWitness :
    ((1 : Perm (Fin 3)) ∈ commutator (Perm (Fin 3)) ∧
      (c[0,1,2] : Perm (Fin 3)) ∈ commutator (Perm (Fin 3)) ∧
      commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      (∀ (A : Type) [CommGroup A] (f : Perm (Fin 3) →* A), f 1 = 1 ∧ f c[0,1,2] = 1) ∧
      (QuotientGroup.mk (1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ commutator (Perm (Fin 3))) =
        QuotientGroup.mk (c[0,1,2] : Perm (Fin 3)) ∧
      (∀ x : Perm (Fin 3), IsConj 1 x ↔ x = 1) ∧
      ¬ IsConj (1 : Perm (Fin 3)) c[0,1,2] ∧
      orderOf (1 : Perm (Fin 3)) = 1 ∧ orderOf (c[0,1,2] : Perm (Fin 3)) = 3) ∧
    (¬ ∀ (G : Type) [Group G] (x y : G),
      (QuotientGroup.mk x : G ⧸ commutator G) = QuotientGroup.mk y →
        IsConj x y ∧ orderOf x = orderOf y) ∧
    (¬ ∀ (G : Type) [Group G] (x y : G), (∀ (A : Type) [CommGroup A] (f : G →* A), f x = f y) →
        IsConj x y ∧ orderOf x = orderOf y) ∧
    ((∀ (G : Type) [CommGroup G], commutator G = ⊥ ∧
        ∀ x y : G, (QuotientGroup.mk x : G ⧸ commutator G) = QuotientGroup.mk y → x = y) ∧
      (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 → ∀ a b : G, a * b = b * a) ∧
      Nat.card (Perm (Fin 3)) = 6 ∧ (¬ ∀ a b : Perm (Fin 3), a * b = b * a)) ∧
    (Nat.card (alternatingGroup (Fin 5)) = 60 ∧ commutator (alternatingGroup (Fin 5)) = ⊤ ∧
      Nat.card (ConjClasses (alternatingGroup (Fin 5))) = 5) := by
  have comm : commutator (Perm (Fin 3)) = alternatingGroup (Fin 3) := by
    refine le_antisymm (Group.Abelianization.commutator_le_ker sign) ?_
    intro g hg
    have : ∀ g : Perm (Fin 3), sign g = 1 → ∃ a b : Perm (Fin 3), ⁅a, b⁆ = g := by
      simp only [commutatorElement_def]; decide +kernel
    obtain ⟨a, b, rfl⟩ := this g (mem_alternatingGroup.1 hg)
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  have hy : (c[0,1,2] : Perm (Fin 3)) ∈ commutator (Perm (Fin 3)) := by
    rw [comm, mem_alternatingGroup]; decide
  have mk : (QuotientGroup.mk (1 : Perm (Fin 3)) : Perm (Fin 3) ⧸ commutator (Perm (Fin 3))) =
      QuotientGroup.mk (c[0,1,2] : Perm (Fin 3)) :=
    ((QuotientGroup.eq_one_iff _).2 hy).symm
  have nc : ¬ IsConj (1 : Perm (Fin 3)) c[0,1,2] := by
    rw [isConj_one_right]; decide
  have maps (A : Type) [CommGroup A] (f : Perm (Fin 3) →* A) : f 1 = 1 ∧ f c[0,1,2] = 1 :=
    ⟨map_one f, Group.Abelianization.commutator_le_ker f hy⟩
  have o3 : orderOf (c[0,1,2] : Perm (Fin 3)) = 3 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact orderOf_eq_prime (by decide) (by decide)
  refine ⟨⟨one_mem _, hy, comm, maps, mk, fun x => isConj_one_right, nc, orderOf_one, o3⟩,
    fun h => nc (h _ _ _ mk).1,
    fun h => nc (h _ _ _ fun A _ f => (maps A f).1.trans (maps A f).2.symm).1, ?_, ?_⟩
  · refine ⟨fun G _ => ?_, fun G _ _ hG a b => ?_, ?_, ?_⟩
    · have hb : commutator G = ⊥ := by
        rw [_root_.commutator_def, commutator_eq_bot_iff_le_centralizer]
        intro x _ y _
        exact mul_comm y x
      refine ⟨hb, fun x y e => ?_⟩
      rw [QuotientGroup.eq, hb, mem_bot, inv_mul_eq_one] at e
      exact e
    · have pos : 0 < Nat.card G := Nat.card_pos
      have cyc (p : ℕ) (hp : p.Prime) (h : Nat.card G = p) : a * b = b * a := by
        have : Fact p.Prime := ⟨hp⟩
        have := isCyclic_of_prime_card h
        exact IsCyclic.commGroup.mul_comm a b
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
          Nat.card G = 5 := by omega
      rcases this with h | h | h | h | h
      · have : Subsingleton G := Finite.card_le_one_iff_subsingleton.1 h.le
        exact Subsingleton.elim _ _
      · exact cyc 2 Nat.prime_two h
      · exact cyc 3 Nat.prime_three h
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact (IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) h).is_comm.comm a b
      · exact cyc 5 Nat.prime_five h
    · rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    · decide
  · have c60 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; rfl
    have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
    refine ⟨c60, ?_, ?_⟩
    · rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (commutator (alternatingGroup (Fin 5)))
        with h | h
      · exfalso
        have nc : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by decide +kernel
        apply nc
        intro a b
        have : ⁅a, b⁆ ∈ commutator (alternatingGroup (Fin 5)) :=
          commutator_mem_commutator (mem_top _) (mem_top _)
        rw [h, mem_bot, commutatorElement_eq_one_iff_mul_comm] at this
        exact this
      · exact h
    · rw [Nat.card_eq_fintype_card]; decide +kernel

end Arche.Lessons.Sol.L8.B34
