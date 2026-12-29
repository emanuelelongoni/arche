import Mathlib
import Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups
import Arche.Lessons.CertFour.PermSmall.NormalS4

/-!
Witnesses for false claims of the cluster `order`.
-/

namespace Arche.Lessons.Sol.L2.B7

open Equiv
open scoped Pointwise

/-! ### Order-preserving maps of lattices -/

def fM : Bool × Bool → Bool := fun x => x.1 || x.2

def gM : Bool × Bool → Fin 4 := fun x =>
  if x.1 then (if x.2 then 3 else 1) else (if x.2 then 2 else 0)

/-- grp.order.false-monotone-is-homomorphism.witness -/
theorem monotone_not_hom :
    (Monotone fM ∧ fM ((true, false) ⊓ (false, true)) = false ∧
      fM (true, false) ⊓ fM (false, true) = true ∧ (∀ x y, fM (x ⊔ y) = fM x ⊔ fM y)) ∧
    (Monotone gM ∧ Function.Bijective gM ∧
      gM ((true, false) ⊓ (false, true)) = 0 ∧ gM (true, false) ⊓ gM (false, true) = 1 ∧
      gM (true, false) ≤ gM (false, true) ∧ ¬ ((true, false) : Bool × Bool) ≤ (false, true)) ∧
    (∀ (α β : Type) [Lattice α] [Lattice β] (f : α → β), Monotone f →
      ∀ x y, f (x ⊓ y) ≤ f x ⊓ f y ∧ f x ⊔ f y ≤ f (x ⊔ y)) ∧
    ¬ (∀ (α β : Type) [Lattice α] [Lattice β] (f : α → β), Monotone f →
      (∀ x y, f (x ⊓ y) = f x ⊓ f y) ∧ (∀ x y, f (x ⊔ y) = f x ⊔ f y)) := by
  have hm : Monotone fM := by unfold Monotone fM; decide
  refine ⟨⟨hm, by decide, by decide, by unfold fM; decide⟩,
    ⟨by unfold Monotone gM; decide, by unfold Function.Bijective Function.Injective Function.Surjective gM; decide,
      by decide, by decide, by decide, by decide⟩,
    fun α β _ _ f hf x y => ⟨hf.map_inf_le x y, hf.le_map_sup x y⟩, fun h => ?_⟩
  have := (h _ _ fM hm).1 (true, false) (false, true)
  revert this
  decide

/-! ### A monotone self-bijection of an infinite poset -/

structure Z' where
  val : ℤ

instance : PartialOrder Z' where
  le m n := m.val = n.val ∨ (0 ≤ m.val ∧ m.val ≤ n.val)
  le_refl _ := Or.inl rfl
  le_trans a b c h1 h2 := by
    change a.val = b.val ∨ (0 ≤ a.val ∧ a.val ≤ b.val) at h1
    change b.val = c.val ∨ (0 ≤ b.val ∧ b.val ≤ c.val) at h2
    omega
  le_antisymm a b h1 h2 := by
    change a.val = b.val ∨ (0 ≤ a.val ∧ a.val ≤ b.val) at h1
    change b.val = a.val ∨ (0 ≤ b.val ∧ b.val ≤ a.val) at h2
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    simp only [Z'.mk.injEq] at *
    omega

lemma le_Z (m n : Z') : m ≤ n ↔ m.val = n.val ∨ (0 ≤ m.val ∧ m.val ≤ n.val) := Iff.rfl

def shift : Z' ≃ Z' where
  toFun a := ⟨a.val + 1⟩
  invFun a := ⟨a.val - 1⟩
  left_inv a := by cases a; simp
  right_inv a := by cases a; simp

/-- grp.order.false-monotone-self-bijection-infinite.witness -/
theorem monotone_self_bijection_infinite :
    Monotone shift ∧ ¬ Monotone shift.symm ∧
    (∀ a : Z', (shift a).val = a.val + 1) ∧
    (∀ k : ℕ, 1 ≤ k → (shift ^ k) ⟨0⟩ = ⟨k⟩ ∧ (shift ^ k) ⟨0⟩ ≠ ⟨0⟩) ∧
    (¬ ∃ p : Z' × Z', p.1 ≤ p.2 ∧ (shift p.1, shift p.2) = ((⟨0⟩ : Z'), (⟨1⟩ : Z'))) ∧
    ¬ (∀ (P : Type) [PartialOrder P] (f : P ≃ P), Monotone f → Monotone f.symm) := by
  have h1 : Monotone shift := by
    intro a b h
    rw [le_Z] at h
    change a.val + 1 = b.val + 1 ∨ (0 ≤ a.val + 1 ∧ a.val + 1 ≤ b.val + 1)
    omega
  have h2 : ¬ Monotone shift.symm := by
    intro h
    have h01 : (⟨0⟩ : Z') ≤ ⟨1⟩ := Or.inr ⟨le_refl _, by decide⟩
    have := h h01
    change (0 : ℤ) - 1 = 1 - 1 ∨ (0 ≤ (0 : ℤ) - 1 ∧ (0 : ℤ) - 1 ≤ 1 - 1) at this
    omega
  refine ⟨h1, h2, fun _ => rfl, fun k hk => ?_, ?_, fun h => h2 (h Z' shift h1)⟩
  · have e : ∀ n : ℕ, (shift ^ n) ⟨0⟩ = ⟨n⟩ := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change (⟨(n : ℤ) + 1⟩ : Z') = ⟨((n + 1 : ℕ) : ℤ)⟩
        simp
    refine ⟨e k, ?_⟩
    rw [e k, Ne, Z'.mk.injEq]
    omega
  · rintro ⟨⟨⟨a⟩, ⟨b⟩⟩, h, e⟩
    rw [Prod.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have f1 : a + 1 = 0 := congrArg Z'.val e1
    have f2 : b + 1 = 1 := congrArg Z'.val e2
    change a = b ∨ (0 ≤ a ∧ a ≤ b) at h
    omega

/-! ### Elements of order two -/

lemma mem_zp2 {G : Type*} [Group G] {g x : G} (h : g * g = 1) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : g ^ (2 : ℤ) = 1 := by rw [zpow_two, h]
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · left; simp [zpow_mul, h2]
    · right; simp [zpow_add, zpow_mul, h2]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-! ### Multiplying by a normal subgroup -/

abbrev V4 := Multiplicative (ZMod 2 × ZMod 2)
def va : V4 := Multiplicative.ofAdd (1, 0)
def vb : V4 := Multiplicative.ofAdd (0, 1)

/-- grp.order.false-multiplying-by-n-is-homomorphism.witness -/
theorem multiplying_by_n :
    let A := Subgroup.zpowers va
    let B := Subgroup.zpowers vb
    let N := Subgroup.zpowers (va * vb)
    (N.Normal ∧ A ⊓ B = ⊥ ∧ (A ⊓ B) ⊔ N = N ∧ A ⊔ N = ⊤ ∧ B ⊔ N = ⊤ ∧
      (A ⊔ N) ⊓ (B ⊔ N) = ⊤ ∧ N ≠ ⊤ ∧ va ∈ A ⊔ N ∧ va ∈ B ⊔ N ∧ va = vb * (va * vb) ∧
      va ∉ (A ⊓ B) ⊔ N) ∧
    (∀ (G : Type) [Group G] (M : Subgroup G) [M.Normal] (H K : Subgroup G),
      (H ⊓ K) ⊔ M ≤ (H ⊔ M) ⊓ (K ⊔ M) ∧ (H ⊔ K) ⊔ M = (H ⊔ M) ⊔ (K ⊔ M) ∧
      ((H ⊔ M : Subgroup G) : Set G) = (H : Set G) * (M : Set G) ∧
      H ≤ H ⊔ M ∧ (H ≤ K → H ⊔ M ≤ K ⊔ M) ∧ (H ⊔ M) ⊔ M = H ⊔ M ∧ (H ⊔ M = H ↔ M ≤ H)) ∧
    ¬ (∀ (G : Type) [Group G] (M : Subgroup G) [M.Normal] (H K : Subgroup G),
      (H ⊓ K) ⊔ M = (H ⊔ M) ⊓ (K ⊔ M)) := by
  intro A B N
  have ha : va * va = 1 := by decide
  have hb : vb * vb = 1 := by decide
  have hab : (va * vb) * (va * vb) = 1 := by decide
  have hN : N.Normal := inferInstance
  have hAB : A ⊓ B = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_inf, mem_zp2 ha, mem_zp2 hb] at hx
    rw [Subgroup.mem_bot]
    rcases hx with ⟨rfl | rfl, h | h⟩
    · rfl
    · rfl
    · exact h
    · exact absurd h (by decide)
  have top : ∀ c : V4, (∀ x : V4, x = 1 ∨ x = c ∨ x = va * vb ∨ x = (va * vb) * c) →
      Subgroup.zpowers c ⊔ N = ⊤ := by
    intro c h
    rw [eq_top_iff]
    intro x _
    have hc : c ∈ Subgroup.zpowers c ⊔ N := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    have hn : va * vb ∈ Subgroup.zpowers c ⊔ N := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    rcases h x with rfl | h | h | h
    · exact one_mem _
    · rw [h]; exact hc
    · rw [h]; exact hn
    · rw [h]; exact mul_mem hn hc
  have hA : A ⊔ N = ⊤ := top va (by decide)
  have hB : B ⊔ N = ⊤ := top vb (by decide)
  have hmeet : (A ⊓ B) ⊔ N = N := by rw [hAB, bot_sup_eq]
  have haN : va ∉ N := by
    change va ∉ Subgroup.zpowers (va * vb)
    rw [mem_zp2 hab]; decide
  refine ⟨⟨hN, hAB, hmeet, hA, hB, by rw [hA, hB, inf_idem], fun h => haN (h ▸ Subgroup.mem_top _),
    hA ▸ Subgroup.mem_top _, hB ▸ Subgroup.mem_top _, by decide, hmeet.symm ▸ haN⟩, ?_, ?_⟩
  · intro G _ M _ H K
    refine ⟨le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _), ?_,
      Subgroup.mul_normal H M, le_sup_left, fun h => sup_le_sup_right h _, ?_, sup_eq_left⟩
    · rw [sup_sup_sup_comm, sup_idem]
    · rw [sup_assoc, sup_idem]
  · intro h
    have := h V4 N A B
    rw [hmeet, hA, hB, inf_idem] at this
    exact haN (this ▸ Subgroup.mem_top _)

/-! ### Non-empty infima -/

/-- grp.order.false-nonempty-infima-suffice.witness -/
theorem nonempty_infima :
    (∀ S : Set ℕ, S.Nonempty → ∃ m ∈ S, IsLeast S m ∧ IsGLB S m) ∧
    ¬ BddAbove (Set.univ : Set ℕ) ∧ (¬ ∃ s, IsLUB (Set.univ : Set ℕ) s) ∧
    upperBounds (Set.univ : Set ℕ) = ∅ ∧
    (∀ x : ℕ, IsGLB (∅ : Set ℕ) x ↔ IsTop x) ∧ (¬ ∃ x : ℕ, IsTop x) ∧
    ¬ (∀ (P : Type) [PartialOrder P], (∀ S : Set P, S.Nonempty → ∃ i, IsGLB S i) →
      (∀ S : Set P, ∃ s, IsLUB S s) ∧ (∀ S : Set P, ∃ i, IsGLB S i)) := by
  have h1 : ∀ S : Set ℕ, S.Nonempty → ∃ m ∈ S, IsLeast S m ∧ IsGLB S m := by
    intro S hS
    have hl : IsLeast S (sInf S) := ⟨Nat.sInf_mem hS, fun x hx => Nat.sInf_le hx⟩
    exact ⟨_, hl.1, hl, hl.isGLB⟩
  have h2 : upperBounds (Set.univ : Set ℕ) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have : x + 1 ≤ x := hx (Set.mem_univ _)
    omega
  have h3 : ¬ ∃ s, IsLUB (Set.univ : Set ℕ) s := by
    rintro ⟨s, hs⟩
    have := hs.1
    rw [h2] at this
    exact this
  refine ⟨h1, ?_, h3, h2, fun x => isGLB_empty_iff, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    rw [h2] at hx
    exact hx
  · rintro ⟨x, hx⟩
    have : x + 1 ≤ x := hx (x + 1)
    omega
  · intro h
    refine h3 ((h ℕ fun S hS => ?_).1 Set.univ)
    obtain ⟨m, _, _, hm⟩ := h1 S hS
    exact ⟨m, hm⟩

/-! ### Normal subgroups in a chain -/

abbrev S3 := Perm (Fin 3)

lemma s3_odd (N : Subgroup S3) (hN : N.Normal) (x : S3) (hx : x ∈ N) (hs : Perm.sign x = -1) :
    N = ⊤ := by
  have key : ∀ x : S3, Perm.sign x = -1 → ∃ i j : Fin 3, i ≠ j ∧ x = swap i j := by decide
  have conj : ∀ i j k l : Fin 3, i ≠ j → k ≠ l → ∃ g : S3, g * swap i j * g⁻¹ = swap k l := by
    decide
  obtain ⟨i, j, hij, rfl⟩ := key x hs
  rw [eq_top_iff, ← Perm.closure_isSwap, Subgroup.closure_le]
  rintro y ⟨k, l, hkl, rfl⟩
  obtain ⟨g, hg⟩ := conj i j k l hij hkl
  rw [← hg]
  exact hN.conj_mem _ hx g

lemma s3_normal (N : Subgroup S3) (hN : N.Normal) :
    N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
  by_cases h : ∃ x ∈ N, Perm.sign x = -1
  · obtain ⟨x, hx, hs⟩ := h
    exact Or.inr (Or.inr (s3_odd N hN x hx hs))
  have le : N ≤ alternatingGroup (Fin 3) := by
    intro x hx
    rw [Perm.mem_alternatingGroup]
    rcases Int.units_eq_one_or (Perm.sign x) with e | e
    · exact e
    · exact absurd ⟨x, hx, e⟩ h
  by_cases hb : N = ⊥
  · exact Or.inl hb
  obtain ⟨⟨x, hx⟩, x1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hb)
  have x1' : x ≠ 1 := fun e => x1 (Subtype.ext e)
  refine Or.inr (Or.inl (le_antisymm le fun y hy => ?_))
  have key : ∀ x y : S3, Perm.sign x = 1 → x ≠ 1 → Perm.sign y = 1 → y = 1 ∨ y = x ∨ y = x⁻¹ := by
    decide
  rcases key x y (Perm.mem_alternatingGroup.mp (le hx)) x1' (Perm.mem_alternatingGroup.mp hy)
    with rfl | rfl | rfl
  · exact one_mem _
  · exact hx
  · exact inv_mem hx

lemma s3_not_cyclic : ¬ IsCyclic S3 := by
  intro h
  have : ∀ a b : S3, a * b = b * a := fun a b => by
    obtain ⟨g, hg⟩ := h.exists_generator
    obtain ⟨m, rfl⟩ := hg a
    obtain ⟨n, rfl⟩ := hg b
    exact (Commute.zpow_zpow_self g m n).eq
  exact absurd (this (swap 0 1) (swap 1 2)) (by decide)

lemma small_chain (G : Type) [Group G] [Finite G] (hc : Nat.card G < 6)
    (h : IsChain (· ≤ ·) {N : Subgroup G | N.Normal}) :
    IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have prime : ∀ p : ℕ, p.Prime → Nat.card G = p →
      IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k := by
    intro p hp e
    have : Fact p.Prime := ⟨hp⟩
    exact ⟨isCyclic_of_prime_card e, p, 1, hp, by rw [e, pow_one]⟩
  have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨ Nat.card G = 5 := by
    omega
  rcases this with e | e | e | e | e
  · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp e).1
    exact ⟨inferInstance, 2, 0, Nat.prime_two, by rw [e, pow_zero]⟩
  · exact prime 2 Nat.prime_two e
  · exact prime 3 Nat.prime_three e
  · refine ⟨?_, 2, 2, Nat.prime_two, by rw [e]; rfl⟩
    by_contra hnc
    have sq : ∀ g : G, g * g = 1 := by
      intro g
      have d : orderOf g ∣ 2 ^ 2 := by
        have := orderOf_dvd_natCard g
        rwa [e] at this
      obtain ⟨k, hk, ek⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
      have : k ≠ 2 := by
        intro hk2
        subst hk2
        exact hnc (isCyclic_of_orderOf_eq_card g (by rw [ek, e]; rfl))
      have : orderOf g ∣ 2 := by
        rw [ek]
        exact (pow_dvd_pow 2 (show k ≤ 1 by omega))
      rw [← pow_two]
      exact orderOf_dvd_iff_pow_eq_one.mp this
    have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_right (sq g)
    have comm : ∀ a b : G, a * b = b * a := fun a b => by
      rw [← inv (a * b), mul_inv_rev, inv a, inv b]
    have normal : ∀ H : Subgroup G, H.Normal := fun H =>
      ⟨fun n hn g => by rw [comm g n, mul_inv_cancel_right]; exact hn⟩
    have c2 : ∀ a : G, a ≠ 1 → Nat.card (Subgroup.zpowers a) = 2 := by
      intro a ha
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by rw [pow_two, sq]) ha
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a, ha⟩ := exists_ne (1 : G)
    have : ∃ b : G, b ∉ Subgroup.zpowers a := by
      by_contra hb
      push Not at hb
      have : Subgroup.zpowers a = ⊤ := by
        rw [eq_top_iff]
        exact fun x _ => hb x
      have := c2 a ha
      rw [‹Subgroup.zpowers a = ⊤›, Subgroup.card_top] at this
      omega
    obtain ⟨b, hb⟩ := this
    have hb1 : b ≠ 1 := fun e => hb (e ▸ one_mem _)
    have ne : Subgroup.zpowers a ≠ Subgroup.zpowers b :=
      fun e => hb (e ▸ Subgroup.mem_zpowers b)
    rcases h (normal _) (normal (Subgroup.zpowers b)) ne with le | le
    · exact ne (Subgroup.eq_of_le_of_card_ge le (by rw [c2 a ha, c2 b hb1]))
    · exact ne (Subgroup.eq_of_le_of_card_ge le (by rw [c2 a ha, c2 b hb1])).symm
  · exact prime 5 Nat.prime_five e

/-- grp.order.false-normal-chain-means-cyclic.witness -/
theorem normal_chain_not_cyclic :
    ((∀ N : Subgroup S3, N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
      (⊥ : Subgroup S3) < alternatingGroup (Fin 3) ∧ alternatingGroup (Fin 3) < ⊤ ∧
      IsChain (· ≤ ·) {N : Subgroup S3 | N.Normal} ∧ ¬ IsCyclic S3 ∧ Nat.card S3 = 6) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 6 →
      IsChain (· ≤ ·) {N : Subgroup G | N.Normal} →
      IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k) ∧
    (let A := Subgroup.zpowers (Multiplicative.ofAdd (3 : ZMod 6))
     let B := Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))
     Nat.card A = 2 ∧ Nat.card B = 3 ∧ ¬ A ≤ B ∧ ¬ B ≤ A) ∧
    (IsChain (· ≤ ·) {N : Subgroup (alternatingGroup (Fin 4)) | N.Normal} ∧
      ¬ IsCyclic (alternatingGroup (Fin 4))) ∧
    (IsChain (· ≤ ·) {N : Subgroup (Perm (Fin 4)) | N.Normal} ∧ ¬ IsCyclic (Perm (Fin 4))) ∧
    (let A := Subgroup.zpowers (swap 0 1 : S3)
     let B := Subgroup.zpowers (swap 0 2 : S3)
     ¬ A.Normal ∧ ¬ B.Normal ∧ ¬ A ≤ B ∧ ¬ B ≤ A) ∧
    ¬ (∀ (G : Type) [Group G], IsChain (· ≤ ·) {N : Subgroup G | N.Normal} →
      IsCyclic G ∧ ∃ p k : ℕ, p.Prime ∧ Nat.card G = p ^ k) := by
  have iff3 : ∀ N : Subgroup S3, N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤ := by
    intro N
    refine ⟨s3_normal N, ?_⟩
    rintro (rfl | rfl | rfl) <;> infer_instance
  have chain3 : IsChain (· ≤ ·) {N : Subgroup S3 | N.Normal} := by
    intro x hx y hy _
    rcases (iff3 x).mp hx with rfl | rfl | rfl <;> rcases (iff3 y).mp hy with rfl | rfl | rfl <;>
      simp
  have card3 : Nat.card S3 = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have alt_lo : (⊥ : Subgroup S3) < alternatingGroup (Fin 3) := by
    rw [bot_lt_iff_ne_bot]
    intro h
    have : finRotate 3 ∈ alternatingGroup (Fin 3) := Perm.mem_alternatingGroup.mpr (by decide)
    rw [h, Subgroup.mem_bot] at this
    exact absurd this (by decide)
  have alt_hi : alternatingGroup (Fin 3) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have : swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := h ▸ Subgroup.mem_top _
    rw [Perm.mem_alternatingGroup] at this
    exact absurd this (by decide)
  refine ⟨⟨iff3, alt_lo, alt_hi, chain3, s3_not_cyclic, card3⟩, fun G _ _ => small_chain G,
    ?_, ?_, ?_, ?_, fun h => s3_not_cyclic (h S3 chain3).1⟩
  · intro A B
    have cA : Nat.card A = 2 := by
      change Nat.card (Subgroup.zpowers _) = 2
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have cB : Nat.card B = 3 := by
      change Nat.card (Subgroup.zpowers _) = 3
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    refine ⟨cA, cB, fun h => ?_, fun h => ?_⟩
    · have := Subgroup.card_dvd_of_le h
      rw [cA, cB] at this
      omega
    · have := Subgroup.card_dvd_of_le h
      rw [cA, cB] at this
      omega
  · constructor
    · intro x hx y hy _
      rcases (Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups.byLattice x).mp hx with
        rfl | rfl | rfl <;>
      rcases (Arche.Lessons.Astra.ZooAlternatingGroupA41.Subgroups.byLattice y).mp hy with
        rfl | rfl | rfl <;> simp
    · intro h
      have : ∀ a b : alternatingGroup (Fin 4), a * b = b * a := fun a b => by
        obtain ⟨g, hg⟩ := h.exists_generator
        obtain ⟨m, rfl⟩ := hg a
        obtain ⟨n, rfl⟩ := hg b
        exact (Commute.zpow_zpow_self g m n).eq
      have := congrArg Subtype.val (this
        ⟨swap 0 1 * swap 1 2, Perm.mem_alternatingGroup.mpr (by decide)⟩
        ⟨swap 1 2 * swap 2 3, Perm.mem_alternatingGroup.mpr (by decide)⟩)
      exact absurd this (by decide)
  · constructor
    · intro x hx y hy _
      obtain ⟨_, _, ⟨a, b, c⟩, _⟩ := Arche.Lessons.CertFour.PermSmall.NormalS4.byClassSizes
      have h1 := a.le
      have h2 := b.le
      have h3 := h1.trans h2
      have iff4 := Arche.Lessons.CertFour.PermSmall.NormalS4.byClassSizes.1
      rcases (iff4 x).mp hx with rfl | rfl | rfl | rfl <;>
      rcases (iff4 y).mp hy with rfl | rfl | rfl | rfl <;>
      simp only [le_refl, le_top, true_or, or_true, h1, h2, h3]
    · intro h
      have : ∀ a b : Perm (Fin 4), a * b = b * a := fun a b => by
        obtain ⟨g, hg⟩ := h.exists_generator
        obtain ⟨m, rfl⟩ := hg a
        obtain ⟨n, rfl⟩ := hg b
        exact (Commute.zpow_zpow_self g m n).eq
      exact absurd (this (swap 0 1) (swap 1 2)) (by decide)
  · intro A B
    have s1 : (swap 0 1 : S3) * swap 0 1 = 1 := by decide
    have s2 : (swap 0 2 : S3) * swap 0 2 = 1 := by decide
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := h.conj_mem _ (Subgroup.mem_zpowers _) (swap 1 2)
      rw [mem_zp2 s1] at this
      exact absurd this (by decide)
    · have := h.conj_mem _ (Subgroup.mem_zpowers _) (swap 1 2)
      rw [mem_zp2 s2] at this
      exact absurd this (by decide)
    · have := h (Subgroup.mem_zpowers _)
      rw [mem_zp2 s2] at this
      exact absurd this (by decide)
    · have := h (Subgroup.mem_zpowers _)
      rw [mem_zp2 s1] at this
      exact absurd this (by decide)

/-! ### The dihedral group of order 8 -/

open DihedralGroup

abbrev D4 := DihedralGroup 4

def Hs : Subgroup D4 := Subgroup.zpowers (sr 0)
def Krs : Subgroup D4 := Subgroup.zpowers (sr 3)
def K1 : Subgroup D4 where
  carrier := {x | x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2}
  one_mem' := Or.inl rfl
  mul_mem' := by
    change ∀ {x y : D4}, (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
      (y = 1 ∨ y = r 2 ∨ y = sr 0 ∨ y = sr 2) →
      (x * y = 1 ∨ x * y = r 2 ∨ x * y = sr 0 ∨ x * y = sr 2)
    decide
  inv_mem' := by
    change ∀ {x : D4}, (x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2) →
      (x⁻¹ = 1 ∨ x⁻¹ = r 2 ∨ x⁻¹ = sr 0 ∨ x⁻¹ = sr 2)
    decide

lemma mem_K1 (x : D4) : x ∈ K1 ↔ x = 1 ∨ x = r 2 ∨ x = sr 0 ∨ x = sr 2 := Iff.rfl
lemma mem_Hs (x : D4) : x ∈ Hs ↔ x = 1 ∨ x = sr 0 := mem_zp2 (by decide)
lemma mem_Krs (x : D4) : x ∈ Krs ↔ x = 1 ∨ x = sr 3 := mem_zp2 (by decide)

lemma card_D4 : Nat.card D4 = 8 := by rw [DihedralGroup.nat_card]

lemma card_K1 : Nat.card K1 = 4 := by
  have : (K1 : Set D4) = (({1, r 2, sr 0, sr 2} : Finset D4) : Set D4) := by
    ext x
    rw [SetLike.mem_coe, mem_K1]
    simp
  change Nat.card (K1 : Set D4) = 4
  rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

lemma K1_index : K1.index = 2 := by
  have := K1.card_mul_index
  rw [card_K1, card_D4] at this
  omega

lemma K1_normal : K1.Normal := Subgroup.normal_of_index_eq_two K1_index

lemma Hs_le_K1 : Hs ≤ K1 := by
  intro x hx
  rw [mem_Hs] at hx
  rw [mem_K1]
  tauto

lemma no_pair_small (G : Type) [Group G] [Finite G] (hc : Nat.card G < 8) (H K : Subgroup G)
    (hle : H ≤ K) (h1 : (H.subgroupOf K).Normal) (h2 : K.Normal) : H.Normal := by
  by_cases hb : H = ⊥
  · rw [hb]; infer_instance
  by_cases hk : H = K
  · rw [hk]; exact h2
  by_cases ht : K = ⊤
  · refine ⟨fun n hn g => ?_⟩
    have hg : g ∈ K := ht ▸ Subgroup.mem_top _
    have := h1.conj_mem ⟨n, hle hn⟩ (Subgroup.mem_subgroupOf.mpr hn) ⟨g, hg⟩
    exact Subgroup.mem_subgroupOf.mp this
  exfalso
  have a : 2 ≤ Nat.card H := by
    have := (Subgroup.one_lt_card_iff_ne_bot H).mpr hb
    omega
  have i1 : 2 ≤ (H.subgroupOf K).index := by
    have n0 : (H.subgroupOf K).index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have n1 : (H.subgroupOf K).index ≠ 1 := by
      rw [Ne, Subgroup.index_eq_one, Subgroup.subgroupOf_eq_top]
      exact fun h => hk (le_antisymm hle h)
    omega
  have i2 : 2 ≤ K.index := by
    have n0 : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    have n1 : K.index ≠ 1 := by rwa [Ne, Subgroup.index_eq_one]
    omega
  have e1 := (H.subgroupOf K).card_mul_index
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at e1
  have e2 := K.card_mul_index
  have : 4 ≤ Nat.card K := e1 ▸ Nat.mul_le_mul a i1
  have : 8 ≤ Nat.card G := e2 ▸ Nat.mul_le_mul this i2
  omega

/-- grp.order.false-normal-in-is-an-order.witness -/
theorem normal_in_not_order :
    (Hs ≤ K1 ∧ (Hs.subgroupOf K1).index = 2 ∧ (Hs.subgroupOf K1).Normal ∧ K1.index = 2 ∧
      K1.Normal ∧ (r 1 : D4) * sr 0 * (r 1)⁻¹ = sr 2 ∧ (sr 2 : D4) ∉ Hs ∧ ¬ Hs.Normal) ∧
    (∀ x, x ∈ Hs.map (MulAut.conj (r 1 : D4)).toMonoidHom ↔ x = 1 ∨ x = sr 2) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → ∀ H K : Subgroup G, H ≤ K →
      (H.subgroupOf K).Normal → K.Normal → H.Normal) ∧
    ¬ (∀ (G : Type) [Group G], IsPartialOrder (Subgroup G)
      (fun H K => H ≤ K ∧ (H.subgroupOf K).Normal)) := by
  have cardH : Nat.card Hs = 2 := by
    change Nat.card (Subgroup.zpowers (sr 0 : D4)) = 2
    rw [Nat.card_zpowers, DihedralGroup.orderOf_sr]
  have idx : (Hs.subgroupOf K1).index = 2 := by
    have := (Hs.subgroupOf K1).card_mul_index
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe Hs_le_K1).toEquiv, cardH, card_K1] at this
    omega
  have n1 : (Hs.subgroupOf K1).Normal := Subgroup.normal_of_index_eq_two idx
  have c : (r 1 : D4) * sr 0 * (r 1)⁻¹ = sr 2 := by decide
  have nm : (sr 2 : D4) ∉ Hs := by rw [mem_Hs]; decide
  have nn : ¬ Hs.Normal := fun h => nm (c ▸ h.conj_mem _ (Subgroup.mem_zpowers _) (r 1))
  refine ⟨⟨Hs_le_K1, idx, n1, K1_index, K1_normal, c, nm, nn⟩, ?_,
    fun G _ _ hc H K => no_pair_small G hc H K, fun h => ?_⟩
  · intro x
    rw [Subgroup.mem_map_equiv, mem_Hs]
    revert x
    decide
  · have := h D4
    have t : ∀ K : Subgroup D4, K.Normal → (K.subgroupOf ⊤).Normal := fun K _ => inferInstance
    exact nn (by
      have a : Hs ≤ K1 ∧ (Hs.subgroupOf K1).Normal := ⟨Hs_le_K1, n1⟩
      have b : K1 ≤ ⊤ ∧ (K1.subgroupOf ⊤).Normal := ⟨le_top, t K1 K1_normal⟩
      have := this.toIsPreorder.toIsTrans.trans _ _ _ a b
      refine ⟨fun n hn g => ?_⟩
      have := this.2.conj_mem ⟨n, Subgroup.mem_top _⟩ (Subgroup.mem_subgroupOf.mpr hn)
        ⟨g, Subgroup.mem_top _⟩
      exact Subgroup.mem_subgroupOf.mp this)

lemma modular_of_permute {G : Type*} [Group G] (H K L : Subgroup G) (hHL : H ≤ L)
    (hp : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    (H ⊔ K) ⊓ L = H ⊔ (K ⊓ L) := by
  apply le_antisymm
  · let P : Subgroup G :=
      { carrier := (H : Set G) * (K : Set G)
        one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one _⟩
        mul_mem' := by
          rintro _ _ ⟨h1, m1, k1, n1, rfl⟩ ⟨h2, m2, k2, n2, rfl⟩
          have : k1 * h2 ∈ (H : Set G) * (K : Set G) := hp ▸ Set.mul_mem_mul n1 m2
          obtain ⟨h, m, k, n, e⟩ := this
          refine ⟨h1 * h, mul_mem m1 m, k * k2, mul_mem n n2, ?_⟩
          change h1 * h * (k * k2) = h1 * k1 * (h2 * k2)
          change h * k = k1 * h2 at e
          rw [mul_assoc h1 h, ← mul_assoc h k, e]
          simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨h, m, k, n, rfl⟩
          have : (h * k)⁻¹ ∈ (K : Set G) * (H : Set G) := by
            rw [mul_inv_rev]
            exact Set.mul_mem_mul (inv_mem n) (inv_mem m)
          exact hp.symm ▸ this }
    have le : H ⊔ K ≤ P :=
      sup_le (fun x hx => ⟨x, hx, 1, one_mem _, mul_one _⟩)
        (fun x hx => ⟨1, one_mem _, x, hx, one_mul _⟩)
    rintro x ⟨hx, hxL⟩
    obtain ⟨h, m, k, n, rfl⟩ := le hx
    have kL : k ∈ L := by
      have := mul_mem (inv_mem (hHL m)) hxL
      simpa using this
    exact mul_mem (Subgroup.mem_sup_left m) (Subgroup.mem_sup_right ⟨n, kL⟩)
  · exact le_inf (sup_le_sup_left inf_le_left _) (sup_le hHL inf_le_right)

/-- grp.order.false-normal-l-suffices.witness -/
theorem normal_l_not_enough :
    (Hs ≤ K1 ∧ K1.index = 2 ∧ K1.Normal ∧ Hs ⊔ Krs = ⊤ ∧ Krs ⊓ K1 = ⊥ ∧
      (Hs ⊔ Krs) ⊓ K1 = K1 ∧ Hs ⊔ (Krs ⊓ K1) = Hs ∧ (Hs ⊔ Krs) ⊓ K1 ≠ Hs ⊔ (Krs ⊓ K1)) ∧
    (∀ (G : Type) [Group G] (H K L : Subgroup G), H ≤ L →
      ((H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) ∨ H.Normal ∨ K.Normal) →
      (H ⊔ K) ⊓ L = H ⊔ (K ⊓ L)) ∧
    ¬ (∀ (G : Type) [Group G] (H K L : Subgroup G), H ≤ L → L.Normal →
      (H ⊔ K) ⊓ L = H ⊔ (K ⊓ L)) ∧
    (∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal ∨ K.Normal →
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) := by
  have perm : ∀ (G : Type) [Group G] (H K : Subgroup G), H.Normal ∨ K.Normal →
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G) := by
    intro G _ H K h
    rcases h with h | h
    · rw [← Subgroup.normal_mul H K, ← Subgroup.mul_normal K H, sup_comm]
    · rw [← Subgroup.mul_normal H K, ← Subgroup.normal_mul K H, sup_comm]
  have top : Hs ⊔ Krs = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have a : (sr 0 : D4) ∈ Hs ⊔ Krs := Subgroup.mem_sup_left (Subgroup.mem_zpowers _)
    have b : (sr 3 : D4) ∈ Hs ⊔ Krs := Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    have rot : ∀ i : ZMod 4, (r i : D4) ∈ Hs ⊔ Krs := by
      intro i
      have e : ∀ i : ZMod 4, (r i : D4) = (sr 3 * sr 0) ^ i.val := by decide
      rw [e i]
      exact pow_mem (mul_mem b a) _
    cases x with
    | r i => exact rot i
    | sr i =>
      have e : (sr i : D4) = sr 0 * r i := by rw [sr_mul_r, zero_add]
      rw [e]
      exact mul_mem a (rot i)
  have bot : Krs ⊓ K1 = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hx, hk⟩
    replace hx : x ∈ Krs := hx
    replace hk : x ∈ K1 := hk
    rw [mem_Krs] at hx
    rw [Subgroup.mem_bot]
    rcases hx with rfl | rfl
    · rfl
    · rw [mem_K1] at hk
      exact absurd hk (by decide)
  have l : (Hs ⊔ Krs) ⊓ K1 = K1 := by rw [top, top_inf_eq]
  have rr : Hs ⊔ (Krs ⊓ K1) = Hs := by rw [bot, sup_bot_eq]
  have ne : (Hs ⊔ Krs) ⊓ K1 ≠ Hs ⊔ (Krs ⊓ K1) := by
    rw [l, rr]
    intro h
    have : (r 2 : D4) ∈ K1 := by rw [mem_K1]; tauto
    rw [h, mem_Hs] at this
    exact absurd this (by decide)
  refine ⟨⟨Hs_le_K1, K1_index, K1_normal, top, bot, l, rr, ne⟩, ?_,
    fun h => ne (h D4 Hs Krs K1 Hs_le_K1 K1_normal), perm⟩
  intro G _ H K L hHL h
  apply modular_of_permute H K L hHL
  rcases h with h | h
  · exact h
  · exact perm G H K h

/-! ### A subgroup of index 3 with no normal subgroup of index 3 inside -/

/-- grp.order.false-normal-subgroup-of-same-index.witness -/
theorem same_index :
    (let H := Subgroup.zpowers (swap 0 1 : S3)
     H.index = 3 ∧ (∀ N : Subgroup S3, N.Normal ↔ N = ⊥ ∨ N = alternatingGroup (Fin 3) ∨ N = ⊤) ∧
     (∀ N : Subgroup S3, N.Normal → N ≤ H → N = ⊥) ∧ (⊥ : Subgroup S3).index = 6 ∧
     H.normalCore = ⊥ ∧ H.normalCore.index = Nat.factorial 3) ∧
    (∀ (G : Type) [Group G] (H : Subgroup G), H.index ≠ 0 →
      (∀ N : Subgroup G, N.Normal → N ≤ H → N ≤ H.normalCore) ∧
      (H.normalCore.index = H.index ↔ H.Normal) ∧
      H.index ∣ H.normalCore.index ∧ H.normalCore.index ∣ Nat.factorial H.index) ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G) (n : ℕ), H.index = n → n ≠ 0 →
      ∃ N : Subgroup G, N.Normal ∧ N ≤ H ∧ N.index = n) := by
  have s1 : (swap 0 1 : S3) * swap 0 1 = 1 := by decide
  have card3 : Nat.card S3 = 6 := by
    rw [Nat.card_perm, Nat.card_fin]; rfl
  have cH : Nat.card (Subgroup.zpowers (swap 0 1 : S3)) = 2 := by
    rw [Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  have iH : (Subgroup.zpowers (swap 0 1 : S3)).index = 3 := by
    have := (Subgroup.zpowers (swap 0 1 : S3)).card_mul_index
    rw [cH, card3] at this
    omega
  have only : ∀ N : Subgroup S3, N.Normal → N ≤ Subgroup.zpowers (swap 0 1 : S3) → N = ⊥ := by
    intro N hN hle
    rcases s3_normal N hN with h | h | h
    · exact h
    · have : finRotate 3 ∈ N := h ▸ Perm.mem_alternatingGroup.mpr (by decide)
      have := hle this
      rw [mem_zp2 s1] at this
      exact absurd this (by decide)
    · have : swap (1 : Fin 3) 2 ∈ N := h ▸ Subgroup.mem_top _
      have := hle this
      rw [mem_zp2 s1] at this
      exact absurd this (by decide)
  have core : (Subgroup.zpowers (swap 0 1 : S3)).normalCore = ⊥ :=
    only _ inferInstance (Subgroup.normalCore_le _)
  have ib : (⊥ : Subgroup S3).index = 6 := by rw [Subgroup.index_bot, card3]
  refine ⟨?_, ?_, ?_⟩
  · intro H
    refine ⟨iH, fun N => ⟨s3_normal N, ?_⟩, only, ib, core, ?_⟩
    · rintro (rfl | rfl | rfl) <;> infer_instance
    · change (Subgroup.zpowers (swap 0 1 : S3)).normalCore.index = _
      rw [core, ib]; rfl
  · intro G _ H h0
    have hle := H.normalCore_le
    have dvd : H.index ∣ H.normalCore.index := Subgroup.index_dvd_of_le hle
    have fac : H.normalCore.index ∣ Nat.factorial H.index := by
      have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h0
      rw [H.normalCore_eq_ker, Subgroup.index_ker]
      have := (MulAction.toPermHom G (G ⧸ H)).range.card_subgroup_dvd_card
      rwa [Nat.card_perm] at this
    refine ⟨fun N hN h => ?_, ⟨fun h => ?_, fun h => ?_⟩, dvd, fac⟩
    · exact Subgroup.normal_le_normalCore.mpr h
    · have m := Subgroup.relIndex_mul_index hle
      rw [h] at m
      have r1 : H.normalCore.relIndex H = 1 := by
        have : H.normalCore.relIndex H * H.index = 1 * H.index := by rw [m, one_mul]
        exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero h0) this
      have e : H.normalCore = H := le_antisymm hle (Subgroup.relIndex_eq_one.mp r1)
      rw [← e]
      infer_instance
    · have e : H.normalCore = H := le_antisymm hle (Subgroup.normal_le_normalCore.mpr le_rfl)
      rw [e]
  · intro h
    obtain ⟨N, hN, hle, hi⟩ := h S3 (Subgroup.zpowers (swap 0 1 : S3)) 3 iH (by omega)
    rw [only N hN hle, ib] at hi
    omega

end Arche.Lessons.Sol.L2.B7
