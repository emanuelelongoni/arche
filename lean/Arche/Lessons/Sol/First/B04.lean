import Mathlib
import Arche.Lessons.Astra.FreePingPong1.Signs
import Arche.Lessons.Astra.SeriesChainConditions1.Independent

/-!
Certificates for worked solutions and for witnesses of false claims (batch B04).
-/

namespace Arche.Lessons.Sol.First.B04

open Subgroup
open scoped Pointwise

/-! ### Centre of a subgroup -/

theorem center_S3 : center (Equiv.Perm (Fin 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [mem_center_iff] at hx
  rw [mem_bot]
  revert x
  decide

/-- grp.cosets.false-centre-of-subgroup-in-centre.witness -/
theorem centre_of_subgroup_witness :
    (∀ x y : alternatingGroup (Fin 3), x * y = y * x) ∧
    center (alternatingGroup (Fin 3)) = ⊤ ∧
    Nat.card (center (alternatingGroup (Fin 3))) = 3 ∧
    center (Equiv.Perm (Fin 3)) = ⊥ ∧
    ¬ (∀ (G : Type) [Group G] (H : Subgroup G), (center H).map H.subtype ≤ center G) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < Nat.card (Equiv.Perm (Fin 3)) →
      ∀ H : Subgroup G, (center H).map H.subtype ≤ center G) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G),
      (center G).subgroupOf H ≤ center H) := by
  have comm : ∀ x y : alternatingGroup (Fin 3), x * y = y * x := by decide
  have top : center (alternatingGroup (Fin 3)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact mem_center_iff.mpr fun g => comm g x
  have card : Nat.card (center (alternatingGroup (Fin 3))) = 3 := by
    rw [top, card_top, Nat.card_eq_fintype_card]
    decide
  refine ⟨comm, top, card, center_S3, ?_, ?_, ?_⟩
  · intro h
    have := h (Equiv.Perm (Fin 3)) (alternatingGroup (Fin 3))
    rw [center_S3, top, le_bot_iff, map_eq_bot_iff_of_injective _ (subtype_injective _)] at this
    rw [top, this] at card
    simp at card
  · intro G _ _ hG H
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card]; decide
    rw [h6] at hG
    have hc : ∀ x y : G, x * y = y * x := by
      have pos : 0 < Nat.card G := Nat.card_pos
      have cases : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
          Nat.card G = 5 := by omega
      have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ x y : G, x * y = y * x := by
        intro p hp h x y
        have : Fact p.Prime := ⟨hp⟩
        have := isCyclic_of_prime_card h
        let _ := IsCyclic.commGroup (α := G)
        exact mul_comm x y
      rcases cases with h | h | h | h | h
      · have := (Nat.card_eq_one_iff_unique.mp h).1
        intro x y
        exact Subsingleton.elim _ _
      · exact cyc 2 Nat.prime_two h
      · exact cyc 3 Nat.prime_three h
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (G := G) (by rw [h]; norm_num)
        exact fun x y => this.is_comm.comm x y
      · exact cyc 5 Nat.prime_five h
    intro x _
    exact mem_center_iff.mpr fun g => hc g x
  · intro G _ H x hx
    rw [mem_center_iff]
    intro g
    exact Subtype.ext (mem_center_iff.mp (mem_subgroupOf.mp hx) g)

/-! ### Wilson by conjugating p-cycles -/

open Equiv Equiv.Perm MulAction in
/-- The argument for every prime, used in `wilson_solution`. -/
theorem wilson_by_cycles (p : ℕ) (hp : p.Prime) :
    let σ : Perm (Fin p) := finRotate p
    let X : Set (Perm (Fin p)) := {τ | τ.cycleType = {p}}
    Nat.card X = (p - 1).factorial ∧
    orderOf σ = p ∧
    (∀ τ ∈ X, ∀ c ∈ zpowers σ, c * τ * c⁻¹ ∈ X) ∧
    {τ ∈ X | σ * τ * σ⁻¹ = τ} = {τ | τ ∈ zpowers σ ∧ τ ≠ 1} ∧
    Nat.card {τ ∈ X | σ * τ * σ⁻¹ = τ} = p - 1 ∧
    (p - 1).factorial ≡ p - 1 [MOD p] ∧
    (((p - 1).factorial : ℕ) : ZMod p) = -1 := by
  intro σ X
  have : Fact p.Prime := ⟨hp⟩
  have h2 := hp.two_le
  have hcyc : σ.IsCycle := isCycle_finRotate_of_le h2
  have hsupp : σ.supportFinset = Finset.univ := supportFinset_finRotate_of_le h2
  have hord : orderOf σ = p := by
    rw [hcyc.orderOf, hsupp, Finset.card_univ, Fintype.card_fin]
  have cardX : Nat.card X = (p - 1).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have := card_of_cycleType_singleton (α := Fin p) (n := p) h2 (by simp)
    rw [Fintype.card_fin, Nat.choose_self, mul_one] at this
    exact this
  have conj : ∀ τ ∈ X, ∀ c : Perm (Fin p), c * τ * c⁻¹ ∈ X := by
    intro τ hτ c
    change (c * τ * c⁻¹).cycleType = {p}
    rw [cycleType_conj]
    exact hτ
  have fixed : {τ ∈ X | σ * τ * σ⁻¹ = τ} = {τ | τ ∈ zpowers σ ∧ τ ≠ 1} := by
    ext τ
    constructor
    · rintro ⟨hτ, h⟩
      have comm : Commute τ σ := by
        have : σ * τ = τ * σ := by rw [← mul_inv_eq_iff_eq_mul]; exact h
        exact this.symm
      obtain ⟨hc, hm⟩ := hcyc.commute_iff.mp comm
      have e : ofSubtype (subtypePerm τ hc) = τ :=
        ofSubtype_subtypePerm hc (fun x _ => by rw [hsupp]; exact Finset.mem_univ x)
      rw [e] at hm
      refine ⟨hm, fun h1 => ?_⟩
      change τ.cycleType = {p} at hτ
      rw [h1, cycleType_one] at hτ
      exact (Multiset.singleton_ne_zero p) hτ.symm
    · rintro ⟨hm, h1⟩
      have o : orderOf τ = p := by
        have d : orderOf τ ∣ p := (orderOf_dvd_of_mem_zpowers hm).trans (dvd_of_eq hord)
        rcases (Nat.dvd_prime hp).mp d with h | h
        · exact absurd (orderOf_eq_one_iff.mp h) h1
        · exact h
      have cyc : τ.IsCycle := by
        refine isCycle_of_prime_order (o.symm ▸ hp) ?_
        have := τ.supportFinset.card_le_univ
        rw [Fintype.card_fin] at this
        omega
      refine ⟨?_, ?_⟩
      · change τ.cycleType = {p}
        rw [cyc.cycleType, ← cyc.orderOf, o]
      · obtain ⟨k, rfl⟩ := hm
        group
  have cardF : Nat.card {τ ∈ X | σ * τ * σ⁻¹ = τ} = p - 1 := by
    rw [fixed]
    have e : {τ | τ ∈ zpowers σ ∧ τ ≠ 1} = (zpowers σ : Set (Perm (Fin p))) \ {1} := by
      ext τ; simp
    rw [e, Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem (one_mem _),
      ← Nat.card_coe_set_eq]
    change Nat.card (zpowers σ) - 1 = p - 1
    rw [Nat.card_zpowers, hord]
  have modeq : (p - 1).factorial ≡ p - 1 [MOD p] := by
    let C := zpowers σ
    let _ : MulAction C X :=
      { smul := fun c τ => ⟨c.1 * τ.1 * c.1⁻¹, conj τ.1 τ.2 c.1⟩
        one_smul := fun τ => Subtype.ext (by
          change (1 : Perm (Fin p)) * τ.1 * 1⁻¹ = τ.1; group)
        mul_smul := fun a b τ => Subtype.ext (by
          change (a.1 * b.1) * τ.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * τ.1 * b.1⁻¹) * a.1⁻¹
          group) }
    have hC : IsPGroup p C := IsPGroup.of_card (n := 1) (by
      rw [pow_one]; exact (Nat.card_zpowers σ).trans hord)
    have key := hC.card_modEq_card_fixedPoints X
    have efix : Nat.card (fixedPoints C X) = Nat.card {τ ∈ X | σ * τ * σ⁻¹ = τ} := by
      refine Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.1.2, ?_⟩
          invFun := fun τ => ⟨⟨τ.1, τ.2.1⟩, ?_⟩
          left_inv := fun x => rfl
          right_inv := fun x => rfl }
      · have := x.2 ⟨σ, mem_zpowers σ⟩
        exact congrArg Subtype.val this
      · rintro ⟨c, hc⟩
        apply Subtype.ext
        change c * τ.1 * c⁻¹ = τ.1
        have h : Commute σ τ.1 := mul_inv_eq_iff_eq_mul.mp τ.2.2
        obtain ⟨k, rfl⟩ := hc
        rw [(h.zpow_left k).eq, mul_inv_cancel_right]
    rw [cardX, efix, cardF] at key
    exact key
  refine ⟨cardX, hord, fun τ hτ c _ => conj τ hτ c, fixed, cardF, modeq, ?_⟩
  have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr modeq
  rw [this, Nat.cast_sub hp.one_le, ZMod.natCast_self]
  simp

set_option maxRecDepth 20000 in
open Equiv Equiv.Perm in
/-- The case p = 5, used in `wilson_solution`. -/
theorem wilson_five :
    let σ : Perm (Fin 5) := finRotate 5
    let X : Finset (Perm (Fin 5)) := {τ | τ.cycleType = {5}}
    let N := X.filter (fun τ => σ * τ * σ⁻¹ ≠ τ)
    let orbit := fun τ : Perm (Fin 5) =>
      Finset.univ.image (fun k : Fin 5 => σ ^ k.val * τ * (σ ^ k.val)⁻¹)
    X.card = 24 ∧ (X.filter (fun τ => σ * τ * σ⁻¹ = τ)).card = 4 ∧ N.card = 20 ∧
    (∀ τ ∈ N, (orbit τ).card = 5 ∧ orbit τ ⊆ N) ∧ (N.image orbit).card = 4 := by
  intro σ X N orbit
  obtain ⟨cardX, _, _, _, cardF, _, _⟩ := wilson_by_cycles 5 Nat.prime_five
  have hX : X.card = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at cardX
    exact cardX
  have hF : (X.filter (fun τ => σ * τ * σ⁻¹ = τ)).card = 4 := by
    have e : {τ : Perm (Fin 5) | τ ∈ {τ : Perm (Fin 5) | τ.cycleType = {5}} ∧
        finRotate 5 * τ * (finRotate 5)⁻¹ = τ} =
        ↑(X.filter (fun τ => σ * τ * σ⁻¹ = τ)) := by
      ext τ
      simp [X, σ]
    rw [e, Nat.card_coe_set_eq, Set.ncard_coe_finset] at cardF
    exact cardF
  have hN : N.card = 20 := by
    have := Finset.card_filter_add_card_filter_not (s := X) (fun τ => σ * τ * σ⁻¹ = τ)
    change _ + N.card = _ at this
    omega
  have h5 : σ ^ 5 = 1 := by decide
  have pow : ∀ a : ℕ, σ ^ a = σ ^ (a % 5) := fun a => pow_eq_pow_mod a h5
  have inj : ∀ τ : Perm (Fin 5), σ * τ * σ⁻¹ ≠ τ → (orbit τ).card = 5 := by
    intro τ hτ
    have : (orbit τ).card = (Finset.univ : Finset (Fin 5)).card := by
      apply Finset.card_image_of_injective
      intro a b hab
      by_contra ne
      apply hτ
      have c : Commute (σ ^ a.val) τ ∨ Commute (σ ^ b.val) τ ∨ True := Or.inr (Or.inr trivial)
      clear c
      have c : Commute ((σ ^ b.val)⁻¹ * σ ^ a.val) τ := by
        change (σ ^ b.val)⁻¹ * σ ^ a.val * τ = τ * ((σ ^ b.val)⁻¹ * σ ^ a.val)
        have := congrArg (fun x => (σ ^ b.val)⁻¹ * x * σ ^ a.val) hab
        simpa [mul_assoc] using this
      have d : ∀ a b : Fin 5, a ≠ b → ∃ m : Fin 5, ((σ ^ b.val)⁻¹ * σ ^ a.val) ^ m.val = σ := by
        decide
      obtain ⟨m, hm⟩ := d a b ne
      have := c.pow_left m.val
      rw [hm] at this
      exact mul_inv_eq_iff_eq_mul.mpr this
    simpa using this
  have stable : ∀ τ ∈ N, orbit τ ⊆ N := by
    intro τ hτ y hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    simp only [N, X, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    refine ⟨by rw [cycleType_conj]; exact hτ.1, fun h => hτ.2 ?_⟩
    have e : σ * (σ ^ k.val * τ * (σ ^ k.val)⁻¹) * σ⁻¹ =
        σ ^ k.val * (σ * τ * σ⁻¹) * (σ ^ k.val)⁻¹ := by
      have c : σ * σ ^ k.val = σ ^ k.val * σ := (Commute.self_pow σ k.val).eq
      calc _ = (σ * σ ^ k.val) * τ * (σ * σ ^ k.val)⁻¹ := by group
        _ = _ := by rw [c]; group
    rw [e] at h
    exact mul_left_cancel (mul_right_cancel h)
  refine ⟨hX, hF, hN, fun τ hτ => ⟨inj τ (Finset.mem_filter.mp hτ).2, stable τ hτ⟩, ?_⟩
  have fiber : ∀ o ∈ N.image orbit, (N.filter (fun τ => orbit τ = o)).card = 5 := by
    intro o ho
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp ho
    have self : ∀ x : Perm (Fin 5), x ∈ orbit x := fun x =>
      Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have sub : ∀ x y : Perm (Fin 5), y ∈ orbit x → orbit y ⊆ orbit x := by
      intro x y hy z hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨⟨(b.val + a.val) % 5, Nat.mod_lt _ (by norm_num)⟩,
        Finset.mem_univ _, ?_⟩
      change σ ^ ((b.val + a.val) % 5) * x * (σ ^ ((b.val + a.val) % 5))⁻¹ = _
      rw [← pow, pow_add]
      group
    have e : N.filter (fun x => orbit x = orbit τ) = orbit τ := by
      ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨_, h⟩
        exact h ▸ self x
      · intro hx
        have xN := stable τ hτ hx
        refine ⟨xN, Finset.eq_of_subset_of_card_le (sub τ x hx) ?_⟩
        rw [inj x (Finset.mem_filter.mp xN).2, inj τ (Finset.mem_filter.mp hτ).2]
    rw [e, inj τ (Finset.mem_filter.mp hτ).2]
  have := Finset.card_eq_sum_card_image orbit N
  rw [Finset.sum_congr rfl fiber, Finset.sum_const, smul_eq_mul, hN] at this
  omega

open Equiv Equiv.Perm in
/-- x.grp.actions.fixed-point-congruence.12.solution -/
theorem wilson_solution :
    (∀ p : ℕ, p.Prime →
      let σ : Perm (Fin p) := finRotate p
      let X : Set (Perm (Fin p)) := {τ | τ.cycleType = {p}}
      Nat.card X = (p - 1).factorial ∧
      orderOf σ = p ∧
      (∀ τ ∈ X, ∀ c ∈ zpowers σ, c * τ * c⁻¹ ∈ X) ∧
      {τ ∈ X | σ * τ * σ⁻¹ = τ} = {τ | τ ∈ zpowers σ ∧ τ ≠ 1} ∧
      Nat.card {τ ∈ X | σ * τ * σ⁻¹ = τ} = p - 1 ∧
      (p - 1).factorial ≡ p - 1 [MOD p] ∧
      (((p - 1).factorial : ℕ) : ZMod p) = -1) ∧
    (let σ : Perm (Fin 5) := finRotate 5
     let X : Finset (Perm (Fin 5)) := {τ | τ.cycleType = {5}}
     let N := X.filter (fun τ => σ * τ * σ⁻¹ ≠ τ)
     let orbit := fun τ : Perm (Fin 5) =>
       Finset.univ.image (fun k : Fin 5 => σ ^ k.val * τ * (σ ^ k.val)⁻¹)
     X.card = 24 ∧ (X.filter (fun τ => σ * τ * σ⁻¹ = τ)).card = 4 ∧ N.card = 20 ∧
     (∀ τ ∈ N, (orbit τ).card = 5 ∧ orbit τ ⊆ N) ∧ (N.image orbit).card = 4) :=
  ⟨wilson_by_cycles, wilson_five⟩

/-! ### A torsion-free abelian group that is not free -/

theorem rat_relation (a c : ℤ) (b d : ℕ) (hb : b ≠ 0) (hd : d ≠ 0) :
    (c * b) • ((a : ℚ) / b) - (a * d) • ((c : ℚ) / d) = 0 := by
  have : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [zsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem rat_dependent (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ s t : ℤ, s ≠ 0 ∧ t ≠ 0 ∧ s • x - t • y = 0 := by
  refine ⟨y.num * x.den, x.num * y.den,
    mul_ne_zero (Rat.num_ne_zero.mpr hy) (by exact_mod_cast x.den_ne_zero),
    mul_ne_zero (Rat.num_ne_zero.mpr hx) (by exact_mod_cast y.den_ne_zero), ?_⟩
  have := rat_relation x.num y.num x.den y.den x.den_ne_zero y.den_ne_zero
  rwa [Rat.num_div_den, Rat.num_div_den] at this

theorem half_not_multiple (x : ℚ) (hx : x ≠ 0) : ∀ n : ℤ, n • x ≠ x / 2 := by
  intro n h
  rw [zsmul_eq_mul] at h
  have h' : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    apply mul_right_cancel₀ hx
    push_cast
    linear_combination 2 * h
  have := Int.cast_injective h'
  omega

/-- A subgroup of ℚ containing 1 and closed under halving is not free. -/
theorem not_free_of_halving (A : AddSubgroup ℚ) (one : (1 : ℚ) ∈ A)
    (half : ∀ x ∈ A, x / 2 ∈ A) : ¬ Module.Free ℤ A := by
  intro free
  let b := Module.Free.chooseBasis ℤ A
  have one0 : (⟨1, one⟩ : A) ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have ne : Nonempty (Module.Free.ChooseBasisIndex ℤ A) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact one0 (b.repr.injective (Subsingleton.elim _ _))
  obtain ⟨i⟩ := ne
  have val0 : ∀ j, (b j : ℚ) ≠ 0 := fun j h => b.ne_zero j (Subtype.ext h)
  have uniq : ∀ j, j = i := by
    intro j
    by_contra ne
    obtain ⟨s, t, hs, _, h⟩ := rat_dependent _ _ (val0 i) (val0 j)
    have h' : s • b i - t • b j = 0 := Subtype.ext (by simpa using h)
    have := congrArg (fun v => b.repr v i) h'
    simp [Finsupp.single_eq_of_ne (Ne.symm ne)] at this
    exact hs this
  let y : A := ⟨(b i : ℚ) / 2, half _ (b i).2⟩
  have rep : b.repr y = Finsupp.single i (b.repr y i) := by
    ext j
    rw [uniq j, Finsupp.single_eq_same]
  have : (b.repr y i) • b i = y := by
    apply b.repr.injective
    rw [map_zsmul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, ← rep]
  exact half_not_multiple _ (val0 i) _ (by simpa [y] using congrArg Subtype.val this)

/-- The fractions with denominator a power of 2. -/
def dyadic : AddSubgroup ℚ where
  carrier := {x | ∃ (a : ℤ) (n : ℕ), x = a / 2 ^ n}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, n, rfl⟩ ⟨b, m, rfl⟩
    refine ⟨a * 2 ^ m + b * 2 ^ n, n + m, ?_⟩
    push_cast
    rw [pow_add]
    field_simp
  neg_mem' := by
    rintro _ ⟨a, n, rfl⟩
    exact ⟨-a, n, by push_cast; ring⟩

/-- grp.abelian.false-torsion-free-is-free.witness -/
theorem torsion_free_not_free_witness :
    (∀ (m : ℕ) (x : ℚ), 1 ≤ m → m • x = 0 → x = 0) ∧
    (¬ Module.Free ℤ ℚ) ∧
    (∀ (a c : ℤ) (b d : ℕ), b ≠ 0 → d ≠ 0 → a ≠ 0 → c ≠ 0 →
      c * b ≠ 0 ∧ a * d ≠ 0 ∧ (c * b) • ((a : ℚ) / b) - (a * d) • ((c : ℚ) / d) = 0) ∧
    (∀ x : ℚ, x ≠ 0 → ∀ n : ℤ, n • x ≠ x / 2) ∧
    (∀ x : ℚ, AddSubgroup.zmultiples x ≠ ⊤) ∧
    ((∀ (m : ℕ) (x : dyadic), 1 ≤ m → m • x = 0 → x = 0) ∧ ¬ Module.Free ℤ dyadic) ∧
    (LinearIndepOn ℤ id ({1} : Set ℚ) ∧
      ∀ y : ℚ, y ≠ 1 → ¬ LinearIndepOn ℤ id ({1, y} : Set ℚ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsLeast {c : ℕ | 1 ≤ c ∧ c • ((1 : ℚ) / k) ∈ AddSubgroup.zmultiples (1 : ℚ)} k) ∧
    (∀ m : ℕ, 1 ≤ m → m • ((1 : ℚ) / (m + 1 : ℕ)) ∉ AddSubgroup.zmultiples (1 : ℚ)) ∧
    ¬ (∀ (A : Type) [AddCommGroup A], (∀ (m : ℕ) (x : A), 1 ≤ m → m • x = 0 → x = 0) →
        Module.Free ℤ A) := by
  have tf : ∀ (m : ℕ) (x : ℚ), 1 ≤ m → m • x = 0 → x = 0 := by
    intro m x hm h
    rw [nsmul_eq_mul, mul_eq_zero] at h
    rcases h with h | h
    · have : m = 0 := by exact_mod_cast h
      omega
    · exact h
  have nf : ¬ Module.Free ℤ ℚ := by
    intro _
    have : Module.Free ℤ (⊤ : AddSubgroup ℚ) :=
      Module.Free.of_equiv (AddSubgroup.topEquiv (G := ℚ)).symm.toIntLinearEquiv
    exact not_free_of_halving ⊤ trivial (fun _ _ => trivial) this
  have least : ∀ k : ℕ, 1 ≤ k →
      IsLeast {c : ℕ | 1 ≤ c ∧ c • ((1 : ℚ) / k) ∈ AddSubgroup.zmultiples (1 : ℚ)} k := by
    intro k hk
    have k0 : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by omega
      exact_mod_cast this
    refine ⟨⟨hk, AddSubgroup.mem_zmultiples_iff.mpr ⟨1, ?_⟩⟩, ?_⟩
    · rw [one_zsmul, nsmul_eq_mul]
      field_simp
    · rintro c ⟨hc, h⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp h
      rw [zsmul_eq_mul, nsmul_eq_mul, mul_one] at hn
      have e : (n : ℚ) * k = c := by rw [hn]; field_simp
      have e' : n * (k : ℤ) = c := by exact_mod_cast e
      have d : (k : ℤ) ∣ c := ⟨n, by rw [← e', mul_comm]⟩
      exact Nat.le_of_dvd hc (by exact_mod_cast d)
  refine ⟨tf, nf, ?_, half_not_multiple, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, least, ?_, ?_⟩
  · intro a c b d hb hd ha hc
    exact ⟨mul_ne_zero hc (by exact_mod_cast hb), mul_ne_zero ha (by exact_mod_cast hd),
      rat_relation a c b d hb hd⟩
  · intro x h
    by_cases hx : x = 0
    · subst hx
      rw [AddSubgroup.zmultiples_zero_eq_bot] at h
      have : (1 : ℚ) ∈ (⊥ : AddSubgroup ℚ) := h ▸ trivial
      exact one_ne_zero (AddSubgroup.mem_bot.mp this)
    · have : x / 2 ∈ AddSubgroup.zmultiples x := h ▸ trivial
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp this
      exact half_not_multiple x hx n hn
  · intro m x hm h
    exact Subtype.ext (tf m x.1 hm (by simpa using congrArg Subtype.val h))
  · refine not_free_of_halving dyadic ⟨1, 0, by simp⟩ ?_
    rintro _ ⟨a, n, rfl⟩
    exact ⟨a, n + 1, by rw [pow_succ]; ring⟩
  · exact LinearIndepOn.singleton (R := ℤ) (v := id) (i := (1 : ℚ)) one_ne_zero
  · intro y hy h
    have y0 : y ≠ 0 := h.ne_zero (Set.mem_insert_of_mem _ rfl)
    obtain ⟨s, t, hs, _, e⟩ := rat_dependent 1 y one_ne_zero y0
    have := (LinearIndepOn.pair_iff id (Ne.symm hy)).mp h s (-t)
      (by simpa [neg_smul, ← sub_eq_add_neg] using e)
    exact hs this.1
  · intro m hm h
    have := (least (m + 1) (by omega)).2 ⟨hm, h⟩
    omega
  · intro h
    exact nf (h ℚ tf)

/-! ### Complements in cyclic groups -/

theorem cyclic_eq_of_card {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G,
      (L : Set G).toFinset = Finset.univ.filter (fun x => x ^ Nat.card L = 1) := by
    intro L
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rw [Set.mem_toFinset] at hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : L)))
    · refine (IsCyclic.card_pow_eq_one_le Nat.card_pos).trans_eq ?_
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
  apply SetLike.coe_injective
  rw [← Set.toFinset_inj, key H, key K, h]

theorem cyclic_exists_card {G : Type*} [Group G] [Finite G] [IsCyclic G] (k : ℕ)
    (hk : k ∣ Nat.card G) : ∃ H : Subgroup G, Nat.card H = k := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have o : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  have n0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have k0 : k ≠ 0 := fun h => n0 (Nat.eq_zero_of_zero_dvd (h ▸ hk))
  refine ⟨zpowers (g ^ (Nat.card G / k)), ?_⟩
  rw [Nat.card_zpowers, orderOf_pow_of_dvd, o, Nat.div_div_self hk n0]
  · exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) hk) (Nat.pos_of_ne_zero k0)).ne'
  · rw [o]; exact Nat.div_dvd_of_dvd hk

/-- The statement of the exercise, used in `cyclic_complement_solution`. -/
theorem cyclic_complement (G : Type*) [Group G] [Finite G] [IsCyclic G] (n d : ℕ)
    (hn : Nat.card G = n) (hd : d ∣ n) (N : Subgroup G) (hN : Nat.card N = d) :
    ((∃ K : Subgroup G, IsComplement' N K) ↔ Nat.gcd d (n / d) = 1) ∧
    (∃ M : Subgroup G, Nat.card M = n / d ∧ (∀ M' : Subgroup G, Nat.card M' = n / d → M' = M) ∧
      (∀ K, IsComplement' N K → K = M) ∧
      Nat.card (N ⊓ M : Subgroup G) = Nat.gcd d (n / d)) := by
  have n0 : 0 < n := hn ▸ Nat.card_pos
  have dm : d * (n / d) = n := Nat.mul_div_cancel' hd
  have md : n / d ∣ Nat.card G := hn.symm ▸ Nat.div_dvd_of_dvd hd
  obtain ⟨M, hM⟩ := cyclic_exists_card (G := G) (n / d) md
  have only : ∀ K, IsComplement' N K → K = M := by
    intro K h
    apply cyclic_eq_of_card
    have e := h.card_mul_card
    rw [hN, hn] at e
    have d0 : 0 < d := Nat.pos_of_dvd_of_pos hd n0
    rw [hM]
    exact Nat.eq_of_mul_eq_mul_left d0 (e.trans dm.symm)
  have inter : Nat.card (N ⊓ M : Subgroup G) = Nat.gcd d (n / d) := by
    have a : Nat.card (N ⊓ M : Subgroup G) ∣ Nat.gcd d (n / d) :=
      Nat.dvd_gcd (hN ▸ card_dvd_of_le inf_le_left) (hM ▸ card_dvd_of_le inf_le_right)
    have sub : ∀ L : Subgroup G, ∀ k, k ∣ Nat.card L → ∃ H : Subgroup G, H ≤ L ∧ Nat.card H = k := by
      intro L k hk
      obtain ⟨H, hH⟩ := cyclic_exists_card (G := L) k hk
      exact ⟨H.map L.subtype, map_subtype_le H, by rw [card_subtype]; exact hH⟩
    obtain ⟨A, hA, cA⟩ := sub N (Nat.gcd d (n / d)) (hN.symm ▸ Nat.gcd_dvd_left _ _)
    obtain ⟨B, hB, cB⟩ := sub M (Nat.gcd d (n / d)) (hM.symm ▸ Nat.gcd_dvd_right _ _)
    have AB : A = B := cyclic_eq_of_card A B (cA.trans cB.symm)
    have b : Nat.gcd d (n / d) ∣ Nat.card (N ⊓ M : Subgroup G) :=
      cA ▸ card_dvd_of_le (le_inf hA (AB ▸ hB))
    exact Nat.dvd_antisymm a b
  refine ⟨?_, M, hM, fun M' h => cyclic_eq_of_card M' M (h.trans hM.symm), only, inter⟩
  constructor
  · rintro ⟨K, h⟩
    have e := only K h
    subst e
    rw [← inter, h.disjoint.eq_bot, card_bot]
  · intro g
    refine ⟨M, isComplement'_of_card_mul_and_disjoint (by rw [hN, hM, hn, dm]) ?_⟩
    rw [disjoint_iff]
    exact card_eq_one.mp (inter.trans g)

/-- The examples, used in `cyclic_complement_solution`. -/
theorem cyclic_complement_examples :
    (∀ N : Subgroup (Multiplicative (ZMod 4)), Nat.card N = 2 → ¬ ∃ K, IsComplement' N K) ∧
    (∀ N : Subgroup (Multiplicative (ZMod 6)), Nat.card N = 2 → ∃ K, IsComplement' N K) ∧
    Nonempty (Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) := by
  refine ⟨fun N hN h => ?_, fun N hN => ?_, ?_⟩
  · have := (cyclic_complement (Multiplicative (ZMod 4)) 4 2
      (by rw [Nat.card_eq_fintype_card]; rfl) (by norm_num) N hN).1.mp h
    exact absurd this (by decide)
  · exact (cyclic_complement (Multiplicative (ZMod 6)) 6 2
      (by rw [Nat.card_eq_fintype_card]; rfl) (by norm_num) N hN).1.mpr (by decide)
  · have e : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
      (ZMod.chineseRemainder (m := 2) (n := 3) (by decide)).toAddEquiv
    exact ⟨e.toMultiplicative.trans (MulEquiv.prodMultiplicative _ _)⟩

/-- x.grp.extensions.split-extensions.09.solution -/
theorem cyclic_complement_solution :
    (∀ (G : Type) [Group G] [Finite G] [IsCyclic G] (n d : ℕ), Nat.card G = n → d ∣ n →
      ∀ N : Subgroup G, Nat.card N = d →
      ((∃ K : Subgroup G, IsComplement' N K) ↔ Nat.gcd d (n / d) = 1) ∧
      (∃ M : Subgroup G, Nat.card M = n / d ∧
        (∀ M' : Subgroup G, Nat.card M' = n / d → M' = M) ∧
        (∀ K, IsComplement' N K → K = M) ∧
        Nat.card (N ⊓ M : Subgroup G) = Nat.gcd d (n / d))) ∧
    (∀ N : Subgroup (Multiplicative (ZMod 4)), Nat.card N = 2 → ¬ ∃ K, IsComplement' N K) ∧
    (∀ N : Subgroup (Multiplicative (ZMod 6)), Nat.card N = 2 → ∃ K, IsComplement' N K) ∧
    Nonempty (Multiplicative (ZMod 6) ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 3)) :=
  ⟨fun G _ _ _ n d hn hd N hN => cyclic_complement G n d hn hd N hN, cyclic_complement_examples⟩

/-! ### A non-normal subgroup of D₄ -/

/-- grp.pgroups.false-every-subgroup-normal.witness -/
theorem d4_nonnormal_witness :
    IsPGroup 2 (DihedralGroup 4) ∧
    (DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ : DihedralGroup 4) =
      DihedralGroup.r 2 * DihedralGroup.sr 0 ∧
    (DihedralGroup.r 2 * DihedralGroup.sr 0 : DihedralGroup 4) ∉
      zpowers (DihedralGroup.sr 0 : DihedralGroup 4) ∧
    ¬ (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).Normal ∧
    zpowers (DihedralGroup.sr 0 : DihedralGroup 4) ⊓ center (DihedralGroup 4) = ⊥ ∧
    ¬ (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], IsPGroup p G →
        ∀ H : Subgroup G, H.Normal) := by
  have pg : IsPGroup 2 (DihedralGroup 4) :=
    IsPGroup.of_card (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)
  have conj : (DihedralGroup.r 1 * DihedralGroup.sr 0 * (DihedralGroup.r 1)⁻¹ : DihedralGroup 4) =
      DihedralGroup.r 2 * DihedralGroup.sr 0 := by decide
  have o : orderOf (DihedralGroup.sr 0 : DihedralGroup 4) = 2 := DihedralGroup.orderOf_sr _
  have mem : ∀ x : DihedralGroup 4, x ∈ zpowers (DihedralGroup.sr 0 : DihedralGroup 4) →
      x = 1 ∨ x = DihedralGroup.sr 0 := by
    intro x hx
    obtain ⟨k, rfl⟩ := hx
    change (DihedralGroup.sr 0 : DihedralGroup 4) ^ k = 1 ∨
      (DihedralGroup.sr 0 : DihedralGroup 4) ^ k = DihedralGroup.sr 0
    have e : (DihedralGroup.sr 0 : DihedralGroup 4) ^ k = DihedralGroup.sr 0 ^ (k % 2) := by
      have := zpow_mod_orderOf (DihedralGroup.sr 0 : DihedralGroup 4) k
      rw [o] at this
      exact this.symm
    rw [e]
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · left; rw [h, zpow_zero]
    · right; rw [h, zpow_one]
  have out : (DihedralGroup.r 2 * DihedralGroup.sr 0 : DihedralGroup 4) ∉
      zpowers (DihedralGroup.sr 0 : DihedralGroup 4) := by
    intro h
    rcases mem _ h with h | h <;> revert h <;> decide
  have nn : ¬ (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).Normal := by
    intro h
    apply out
    rw [← conj]
    exact h.conj_mem _ (mem_zpowers _) _
  refine ⟨pg, conj, out, nn, ?_, ?_⟩
  · rw [eq_bot_iff]
    rintro x ⟨hx, hz⟩
    rcases mem x hx with rfl | rfl
    · exact one_mem _
    · have := mem_center_iff.mp hz (DihedralGroup.r 1)
      exact absurd this (by decide)
  · intro h
    exact nn (h 2 Nat.prime_two (DihedralGroup 4) pg _)

/-! ### Chain conditions -/

section Chains

variable {G H : Type*} [Group G] [Group H]

/-- Two comparable subgroups of a product with the same trace on the first factor and the same
image in the second are equal, so this map is strictly monotone. -/
theorem prod_strictMono :
    StrictMono (fun K : Subgroup (G × H) =>
      (K.comap (MonoidHom.inl G H), K.map (MonoidHom.snd G H))) := by
  intro K L h
  refine lt_of_le_of_ne ⟨comap_mono h.le, map_mono h.le⟩ (fun e => h.ne ?_)
  obtain ⟨e1, e2⟩ := Prod.ext_iff.mp e
  refine le_antisymm h.le (fun x hx => ?_)
  have : x.2 ∈ K.map (MonoidHom.snd G H) := by
    change K.map (MonoidHom.snd G H) = L.map (MonoidHom.snd G H) at e2
    rw [e2]; exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := this
  have mem : x * y⁻¹ ∈ L := mul_mem hx (inv_mem (h.le hy))
  have eq : x * y⁻¹ = (x.1 * y.1⁻¹, 1) := by
    refine Prod.ext rfl ?_
    change x.2 * y.2⁻¹ = 1
    rw [show y.2 = x.2 from hxy, mul_inv_cancel]
  rw [eq] at mem
  have : x.1 * y.1⁻¹ ∈ K.comap (MonoidHom.inl G H) := by
    change K.comap (MonoidHom.inl G H) = L.comap (MonoidHom.inl G H) at e1
    rw [e1]; exact mem
  have k : x * y⁻¹ ∈ K := eq ▸ this
  simpa using mul_mem k hy

theorem max_prod [WellFoundedGT (Subgroup G)] [WellFoundedGT (Subgroup H)] :
    WellFoundedGT (Subgroup (G × H)) := prod_strictMono.wellFoundedGT

theorem min_prod [WellFoundedLT (Subgroup G)] [WellFoundedLT (Subgroup H)] :
    WellFoundedLT (Subgroup (G × H)) := prod_strictMono.wellFoundedLT

theorem max_of_injective (f : G →* H) (hf : Function.Injective f) [WellFoundedGT (Subgroup H)] :
    WellFoundedGT (Subgroup G) :=
  (show StrictMono (map f) from fun _ _ h =>
    lt_of_le_of_ne (map_mono h.le) fun e => h.ne (map_injective hf e)).wellFoundedGT

theorem min_of_injective (f : G →* H) (hf : Function.Injective f) [WellFoundedLT (Subgroup H)] :
    WellFoundedLT (Subgroup G) :=
  (show StrictMono (map f) from fun _ _ h =>
    lt_of_le_of_ne (map_mono h.le) fun e => h.ne (map_injective hf e)).wellFoundedLT

end Chains

open Arche.Lessons.GroupSeries.Defs in
theorem min_iff (G : Type*) [Group G] :
    MinOn G (fun _ => True) ↔ WellFoundedLT (Subgroup G) := by
  rw [← wellFoundedGT_dual_iff, wellFoundedGT_iff_monotone_chain_condition]
  constructor
  · intro h a
    obtain ⟨n, hn⟩ := h (fun i => OrderDual.ofDual (a i)) (fun _ => trivial)
      (fun i j hij => a.monotone hij)
    exact ⟨n, fun m hm => (hn m hm).symm⟩
  · intro h H _ anti
    obtain ⟨n, hn⟩ := h ⟨fun i => OrderDual.toDual (H i), fun i j hij => anti hij⟩
    exact ⟨n, fun i hi => (hn i hi).symm⟩

theorem min_pi (ι : Type) [Finite ι] :
    ∀ (G : ι → Type) [∀ i, Group (G i)], (∀ i, WellFoundedLT (Subgroup (G i))) →
      WellFoundedLT (Subgroup (∀ i, G i)) := by
  refine Finite.induction_empty_option (P := fun ι => ∀ (G : ι → Type) [∀ i, Group (G i)],
    (∀ i, WellFoundedLT (Subgroup (G i))) → WellFoundedLT (Subgroup (∀ i, G i))) ?_ ?_ ?_ ι
  · intro α β e ih G _ h
    have := ih (fun a => G (e a)) (fun a => h (e a))
    exact min_of_injective (H := ∀ a, G (e a))
      { toFun := fun f a => f (e a), map_one' := rfl, map_mul' := fun _ _ => rfl }
      (fun f g hfg => by
        funext b
        obtain ⟨a, rfl⟩ := e.surjective b
        exact congrFun hfg a)
  · intro G _ _
    infer_instance
  · intro α _ ih G _ h
    have := ih (fun a => G (some a)) (fun a => h (some a))
    have := h none
    have := min_prod (G := G none) (H := ∀ a, G (some a))
    exact min_of_injective (H := G none × (∀ a, G (some a)))
      { toFun := fun f => (f none, fun a => f (some a)), map_one' := rfl,
        map_mul' := fun _ _ => rfl }
      (fun f g hfg => by
        funext b
        cases b with
        | none => exact congrArg Prod.fst hfg
        | some a => exact congrFun (congrArg Prod.snd hfg) a)

/-- x.grp.series.chain-conditions.06.solution -/
theorem chain_conditions_products :
    (∀ (G H : Type) [Group G] [Group H],
      (((MonoidHom.inl G H).range = (MonoidHom.snd G H).ker ∧ (MonoidHom.inl G H).range.Normal ∧
        Function.Surjective (MonoidHom.snd G H) ∧
        Nonempty (G ≃* (MonoidHom.inl G H).range) ∧
        Nonempty ((G × H) ⧸ (MonoidHom.snd G H).ker ≃* H)) ∧
      (WellFoundedGT (Subgroup (G × H)) ↔
        WellFoundedGT (Subgroup G) ∧ WellFoundedGT (Subgroup H)) ∧
      (WellFoundedLT (Subgroup (G × H)) ↔
        WellFoundedLT (Subgroup G) ∧ WellFoundedLT (Subgroup H)))) ∧
    (∀ n : ℕ, WellFoundedGT (Subgroup (Multiplicative (Fin n → ℤ)))) ∧
    (∀ (ι : Type) [Finite ι] (G : ι → Type) [∀ i, Group (G i)],
      (∀ i, Finite (G i) ∨ ∃ p : ℕ, p.Prime ∧
        Nonempty (G i ≃* Multiplicative (Arche.Lessons.Astra.AbelianDivisible1.Prufer.P p))) →
      WellFoundedLT (Subgroup (∀ i, G i))) ∧
    (∀ (A : Type) [CommGroup A] [Group.FG A],
      WellFoundedGT (Subgroup A) ∧ ∀ K : Subgroup A, K.FG) := by
  have noeth : ∀ (A : Type) [CommGroup A] [Group.FG A],
      WellFoundedGT (Subgroup A) ∧ ∀ K : Subgroup A, K.FG := by
    intro A _ _
    have : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
    let e : Subgroup A ≃o Submodule ℤ (Additive A) :=
      Subgroup.toAddSubgroup.trans AddSubgroup.toIntSubmodule
    refine ⟨e.strictMono.wellFoundedGT, fun K => ?_⟩
    have h : (e K).FG := IsNoetherian.noetherian _
    exact (Subgroup.fg_iff_add_fg K).mpr ((Submodule.fg_iff_addSubgroup_fg (e K)).mp h)
  refine ⟨?_, ?_, ?_, noeth⟩
  · intro G H _ _
    have ker : (MonoidHom.inl G H).range = (MonoidHom.snd G H).ker := by
      ext x
      constructor
      · rintro ⟨g, rfl⟩
        exact MonoidHom.mem_ker.mpr rfl
      · intro h
        exact ⟨x.1, Prod.ext rfl (MonoidHom.mem_ker.mp h).symm⟩
    have inl : Function.Injective (MonoidHom.inl G H) := fun a b h => congrArg Prod.fst h
    have inr : Function.Injective (MonoidHom.inr G H) := fun a b h => congrArg Prod.snd h
    have surj : Function.Surjective (MonoidHom.snd G H) := fun h => ⟨(1, h), rfl⟩
    refine ⟨⟨ker, ker ▸ inferInstance, surj, ⟨MonoidHom.ofInjective inl⟩,
      ⟨QuotientGroup.quotientKerEquivOfSurjective _ surj⟩⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro _
      exact ⟨max_of_injective _ inl, max_of_injective _ inr⟩
    · rintro ⟨_, _⟩
      exact max_prod
    · intro _
      exact ⟨min_of_injective _ inl, min_of_injective _ inr⟩
    · rintro ⟨_, _⟩
      exact min_prod
  · intro n
    exact (noeth (Multiplicative (Fin n → ℤ))).1
  · intro ι _ G _ h
    apply min_pi ι G
    intro i
    rcases h i with hf | ⟨p, hp, ⟨e⟩⟩
    · infer_instance
    · have := (min_iff _).mp
        (Arche.Lessons.Astra.SeriesChainConditions1.Independent.independent.{0}.2.1 p hp).1
      exact min_of_injective e.toMonoidHom e.injective

/-! ### Ping-pong checked on generators only -/

open Arche.Lessons.Astra.FreePingPong1 Mobius Shared ModularGroup in
/-- grp.free.false-ping-pong-checked-on-generators-only.witness -/
theorem ping_pong_generators_witness :
    let a : Proj := bar U
    let b : Proj := bar S
    let A : Set Ω := {z | z.val < 0}
    let B : Set Ω := {z | 0 < z.val}
    (∀ z : Ω, (a • z).val = -1 / (z.val + 1)) ∧ (∀ z : Ω, (b • z).val = -1 / z.val) ∧
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    a • B ⊆ A ∧ a⁻¹ • B ⊆ A ∧ a⁻¹ = a ^ 2 ∧ b • A ⊆ B ∧ b⁻¹ • A ⊆ B ∧ b⁻¹ = b ∧
    a ^ 3 = 1 ∧ b ^ 2 = 1 ∧ ¬ (a • A ⊆ A) ∧ a ^ 3 • B = B ∧ ¬ (a ^ 3 • B ⊆ A) ∧
    ¬ Function.Injective (FreeGroup.lift (fun i : Bool => if i then a else b)) ∧
    Subgroup.closure ({a, b} : Set Proj) = ⊤ ∧
    (Function.Bijective (Monoid.CoprodI.lift inc) ∧
      Monoid.CoprodI.lift inc (Monoid.CoprodI.of (unitGen true)) = a ∧
      Monoid.CoprodI.lift inc (Monoid.CoprodI.of (unitGen false)) = b) ∧
    ¬ (∀ (G : Type) [Group G] (X : Type) [MulAction G X] (a b : G) (A B : Set X),
        Disjoint A B → A.Nonempty → B.Nonempty →
        a • B ⊆ A → a⁻¹ • B ⊆ A → b • A ⊆ B → b⁻¹ • A ⊆ B →
        Function.Injective (FreeGroup.lift (fun i : Bool => if i then a else b))) := by
  intro a b A B
  obtain ⟨_, ⟨_, _, _, _, gen2⟩, ⟨bij, img, _⟩, _⟩ := Signs.certificate
  have a3 : a ^ 3 = 1 := by
    rw [← map_pow]; exact (ker _).mpr (.inr cubeU)
  have b2 : b ^ 2 = 1 := by
    rw [← map_pow]; exact (ker _).mpr (.inr sqS)
  have ainv : a⁻¹ = a ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact a3)
  have binv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by rw [← pow_two]; exact b2)
  have pos : 0 < Real.sqrt 2 := by positivity
  have neA : A.Nonempty := ⟨⟨_, irrational_sqrt_two.neg⟩, neg_neg_of_pos pos⟩
  have neB : B.Nonempty := ⟨⟨_, irrational_sqrt_two⟩, pos⟩
  have dis : Disjoint A B := Set.disjoint_left.mpr fun x h g =>
    lt_asymm (show x.val < 0 from h) g
  have aB : a • B ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    change (bar U • z).val < 0
    rw [smul_U]
    have : 0 < z.val := hz
    exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have a'B : a⁻¹ • B ⊆ A := by
    rintro _ ⟨z, hz, rfl⟩
    rw [ainv]
    change (bar U ^ 2 • z).val < 0
    rw [smul_U_sq]
    have : 0 < z.val := hz
    linarith [one_div_pos.mpr this]
  have bA : b • A ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩
    change 0 < (bar S • z).val
    rw [smul_S]
    exact div_pos_of_neg_of_neg (by norm_num) hz
  have b'A : b⁻¹ • A ⊆ B := binv.symm ▸ bA
  have aA : ¬ (a • A ⊆ A) := by
    intro h
    have irr : Irrational (-(Real.sqrt 2)) := irrational_sqrt_two.neg
    let z : Ω := ⟨_, irr⟩
    have hz : z ∈ A := neg_neg_of_pos pos
    have : (a • z).val < 0 := h (Set.smul_mem_smul_set hz)
    change (bar U • z).val < 0 at this
    rw [smul_U] at this
    have lt : 1 < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have : 0 < -1 / (z.val + 1) :=
      div_pos_of_neg_of_neg (by norm_num) (by change -(Real.sqrt 2) + 1 < 0; linarith)
    linarith
  have a3B : a ^ 3 • B = B := by rw [a3, one_smul]
  have a3A : ¬ (a ^ 3 • B ⊆ A) := by
    intro h
    rw [a3B] at h
    obtain ⟨x, hx⟩ := neB
    exact Set.disjoint_left.mp dis (h hx) hx
  have notinj : ¬ Function.Injective (FreeGroup.lift (fun i : Bool => if i then a else b)) := by
    intro h
    have e : FreeGroup.of false ^ 2 = 1 := h (by
      rw [map_pow, map_one, FreeGroup.lift_apply_of]
      exact b2)
    exact (by decide : FreeGroup.of false ^ 2 ≠ (1 : FreeGroup Bool)) e
  have gens : Subgroup.closure ({a, b} : Set Proj) = ⊤ := by
    rw [Set.pair_comm]; exact gen2
  refine ⟨smul_U, smul_S, neA, neB, dis, aB, a'B, ainv, bA, b'A, binv, a3, b2, aA, a3B, a3A,
    notinj, gens, ⟨bij, img true, img false⟩, ?_⟩
  intro h
  exact notinj (h Proj Ω a b A B dis neA neB aB a'B bA b'A)

/-! ### Quotients by the centre do not separate groups -/

open DihedralGroup in
def d6ToS3 : DihedralGroup 6 →* Equiv.Perm (ZMod 3) where
  toFun x := match x with
    | r i => Equiv.addRight (ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) i)
    | sr i => Equiv.subLeft (-(ZMod.castHom (by norm_num : 3 ∣ 6) (ZMod 3) i))
  map_one' := by decide
  map_mul' := by decide

open QuaternionGroup in
def dicToS3 : QuaternionGroup 3 →* Equiv.Perm (ZMod 3) where
  toFun x := match x with
    | a i => Equiv.addRight (ZMod.castHom (by norm_num : 3 ∣ 2 * 3) (ZMod 3) i)
    | xa i => Equiv.subLeft (-(ZMod.castHom (by norm_num : 3 ∣ 2 * 3) (ZMod 3) i))
  map_one' := by decide
  map_mul' := by decide

open DihedralGroup in
def d4ToV : DihedralGroup 4 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x := match x with
    | r i => Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i, 0)
    | sr i => Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2) i, 1)
  map_one' := by decide
  map_mul' := by decide

open QuaternionGroup in
def q8ToV : QuaternionGroup 2 →* Multiplicative (ZMod 2 × ZMod 2) where
  toFun x := match x with
    | a i => Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 2 * 2) (ZMod 2) i, 0)
    | xa i => Multiplicative.ofAdd (ZMod.castHom (by norm_num : 2 ∣ 2 * 2) (ZMod 2) i, 1)
  map_one' := by decide
  map_mul' := by decide

theorem quotient_of_hom {G H : Type*} [Group G] [Group H] (f : G →* H)
    (surj : Function.Surjective f) (ker : f.ker = center G) : Nonempty (G ⧸ center G ≃* H) :=
  ⟨(QuotientGroup.quotientMulEquivOfEq ker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f surj)⟩

theorem not_iso_of_card_sq {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    [DecidableEq G] [DecidableEq H]
    (h : (Finset.univ.filter (fun x : G => x * x = 1)).card ≠
      (Finset.univ.filter (fun x : H => x * x = 1)).card) : IsEmpty (G ≃* H) := by
  refine ⟨fun e => h ?_⟩
  refine Finset.card_equiv e.toEquiv (fun x => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change x * x = 1 ↔ e x * e x = 1
  rw [← map_mul, map_eq_one_iff e e.injective]

/-- grp.classification.false-quotient-by-centre-separates.witness -/
theorem quotient_by_centre_witness :
    let r : DihedralGroup 6 := DihedralGroup.r 1
    let s : DihedralGroup 6 := DihedralGroup.sr 0
    let a : QuaternionGroup 3 := QuaternionGroup.a 1
    let b : QuaternionGroup 3 := QuaternionGroup.xa 0
    (Nat.card (DihedralGroup 6) = 12 ∧ Nat.card (QuaternionGroup 3) = 12) ∧
    (¬ (∀ x y : DihedralGroup 6, x * y = y * x) ∧
      ¬ (∀ x y : QuaternionGroup 3, x * y = y * x)) ∧
    (orderOf r = 6 ∧ orderOf a = 6 ∧ r ^ 3 ≠ 1 ∧ a ^ 3 ≠ 1) ∧
    (∀ z, z ∈ center (DihedralGroup 6) ↔ z = 1 ∨ z = r ^ 3) ∧
    (∀ z, z ∈ center (QuaternionGroup 3) ↔ z = 1 ∨ z = a ^ 3) ∧
    Nonempty (DihedralGroup 6 ⧸ center (DihedralGroup 6) ≃* Equiv.Perm (Fin 3)) ∧
    Nonempty (QuaternionGroup 3 ⧸ center (QuaternionGroup 3) ≃* Equiv.Perm (Fin 3)) ∧
    (orderOf (r : DihedralGroup 6 ⧸ center (DihedralGroup 6)) = 3 ∧
      orderOf (s : DihedralGroup 6 ⧸ center (DihedralGroup 6)) = 2 ∧
      (s : DihedralGroup 6 ⧸ center (DihedralGroup 6)) *
        (r : DihedralGroup 6 ⧸ center (DihedralGroup 6)) * (s : DihedralGroup 6 ⧸ _)⁻¹ =
        (r : DihedralGroup 6 ⧸ center (DihedralGroup 6))⁻¹) ∧
    (orderOf (a : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) = 3 ∧
      orderOf (b : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) = 2 ∧
      (b : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) *
        (a : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) * (b : QuaternionGroup 3 ⧸ _)⁻¹ =
        (a : QuaternionGroup 3 ⧸ center (QuaternionGroup 3))⁻¹) ∧
    IsEmpty (DihedralGroup 6 ≃* QuaternionGroup 3) ∧
    (orderOf s = 2 ∧ orderOf (r ^ 3 * s) = 2 ∧ orderOf b = 4 ∧ orderOf (a ^ 3 * b) = 4) ∧
    (¬ (∀ x y : DihedralGroup 4, x * y = y * x) ∧
      ¬ (∀ x y : QuaternionGroup 2, x * y = y * x) ∧
      Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (QuaternionGroup 2) = 8 ∧
      Nonempty (DihedralGroup 4 ⧸ center (DihedralGroup 4) ≃* Multiplicative (ZMod 2 × ZMod 2)) ∧
      Nonempty (QuaternionGroup 2 ⧸ center (QuaternionGroup 2) ≃*
        Multiplicative (ZMod 2 × ZMod 2)) ∧
      IsEmpty (DihedralGroup 4 ≃* QuaternionGroup 2)) ∧
    (∀ (G H : Type) [Group G] [Group H], (G ≃* H) → Nonempty (G ⧸ center G ≃* H ⧸ center H)) ∧
    ¬ (∀ (G H : Type) [Group G] [Group H] [Finite G] [Finite H],
      ¬ (∀ x y : G, x * y = y * x) → ¬ (∀ x y : H, x * y = y * x) →
      Nat.card G = Nat.card H → Nonempty (G ⧸ center G ≃* H ⧸ center H) → Nonempty (G ≃* H)) := by
  intro r s a b
  have cD : Nat.card (DihedralGroup 6) = 12 := by rw [DihedralGroup.nat_card]
  have cQ : Nat.card (QuaternionGroup 3) = 12 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have nD : ¬ (∀ x y : DihedralGroup 6, x * y = y * x) := by decide
  have nQ : ¬ (∀ x y : QuaternionGroup 3, x * y = y * x) := by decide
  have zD : ∀ z, z ∈ center (DihedralGroup 6) ↔ z = 1 ∨ z = r ^ 3 := by
    intro z
    rw [mem_center_iff]
    revert z
    decide
  have zQ : ∀ z, z ∈ center (QuaternionGroup 3) ↔ z = 1 ∨ z = a ^ 3 := by
    intro z
    rw [mem_center_iff]
    revert z
    decide
  have kD : d6ToS3.ker = center (DihedralGroup 6) := by
    ext z
    rw [MonoidHom.mem_ker, zD]
    revert z
    decide
  have kQ : dicToS3.ker = center (QuaternionGroup 3) := by
    ext z
    rw [MonoidHom.mem_ker, zQ]
    revert z
    decide
  have sD : Function.Surjective d6ToS3 := by
    unfold Function.Surjective; decide
  have sQ : Function.Surjective dicToS3 := by
    unfold Function.Surjective; decide
  let e3 : Equiv.Perm (ZMod 3) ≃* Equiv.Perm (Fin 3) := MulEquiv.refl _
  have qD : Nonempty (DihedralGroup 6 ⧸ center (DihedralGroup 6) ≃* Equiv.Perm (Fin 3)) :=
    (quotient_of_hom _ sD kD).map (fun e => e.trans e3)
  have qQ : Nonempty (QuaternionGroup 3 ⧸ center (QuaternionGroup 3) ≃* Equiv.Perm (Fin 3)) :=
    (quotient_of_hom _ sQ kQ).map (fun e => e.trans e3)
  have ordD : ∀ (x : DihedralGroup 6) (p : ℕ) [Fact p.Prime], x ^ p ∈ center (DihedralGroup 6) →
      x ∉ center (DihedralGroup 6) → orderOf (x : DihedralGroup 6 ⧸ center (DihedralGroup 6)) = p := by
    intro x p _ h1 h2
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr h1
    · exact fun h => h2 ((QuotientGroup.eq_one_iff _).mp h)
  have ordQ : ∀ (x : QuaternionGroup 3) (p : ℕ) [Fact p.Prime],
      x ^ p ∈ center (QuaternionGroup 3) → x ∉ center (QuaternionGroup 3) →
      orderOf (x : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) = p := by
    intro x p _ h1 h2
    refine orderOf_eq_prime ?_ ?_
    · rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr h1
    · exact fun h => h2 ((QuotientGroup.eq_one_iff _).mp h)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have invD : (s : DihedralGroup 6 ⧸ center (DihedralGroup 6)) *
      (r : DihedralGroup 6 ⧸ center (DihedralGroup 6)) * (s : DihedralGroup 6 ⧸ _)⁻¹ =
      (r : DihedralGroup 6 ⧸ center (DihedralGroup 6))⁻¹ := by
    have : s * r * s⁻¹ = r⁻¹ := by decide
    exact congrArg (QuotientGroup.mk' (center (DihedralGroup 6))) this
  have invQ : (b : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) *
      (a : QuaternionGroup 3 ⧸ center (QuaternionGroup 3)) *
      (b : QuaternionGroup 3 ⧸ _)⁻¹ = (a : QuaternionGroup 3 ⧸ center (QuaternionGroup 3))⁻¹ := by
    have : b * a * b⁻¹ = a⁻¹ := by decide
    exact congrArg (QuotientGroup.mk' (center (QuaternionGroup 3))) this
  have noniso : IsEmpty (DihedralGroup 6 ≃* QuaternionGroup 3) :=
    not_iso_of_card_sq (by decide)
  have pow2 : ∀ {M : Type} [Monoid M] [DecidableEq M] (x : M), x ^ 2 = 1 → x ≠ 1 →
      orderOf x = 2 := fun x h1 h2 => orderOf_eq_prime h1 h2
  have pow4 : ∀ {M : Type} [Monoid M] (x : M), x ^ 4 = 1 → x ^ 2 ≠ 1 → orderOf x = 4 := by
    intro M _ x h1 h2
    exact orderOf_eq_prime_pow (p := 2) (n := 1) h2 h1
  have six : ∀ {M : Type} [Monoid M] (x : M), x ^ 6 = 1 → x ^ 3 ≠ 1 → x ^ 2 ≠ 1 →
      orderOf x = 6 := by
    intro M _ x h6 h3 h2
    refine orderOf_eq_of_pow_and_pow_div_prime h6 ?_
    intro p hp hd
    have le := Nat.le_of_dvd (by norm_num : 0 < 6) hd
    have := hp.two_le
    interval_cases p
    · exact h3
    · exact h2
    all_goals first | (exact absurd hp (by decide)) | (exact absurd hd (by decide))
  have oD : ¬ (∀ x y : DihedralGroup 4, x * y = y * x) := by decide
  have oQ : ¬ (∀ x y : QuaternionGroup 2, x * y = y * x) := by decide
  have k4 : d4ToV.ker = center (DihedralGroup 4) := by
    ext z
    rw [MonoidHom.mem_ker, mem_center_iff]
    revert z
    decide
  have k8 : q8ToV.ker = center (QuaternionGroup 2) := by
    ext z
    rw [MonoidHom.mem_ker, mem_center_iff]
    revert z
    decide
  have s4 : Function.Surjective d4ToV := by
    unfold Function.Surjective; decide
  have s8 : Function.Surjective q8ToV := by
    unfold Function.Surjective; decide
  have c4 : Nat.card (DihedralGroup 4) = 8 := by rw [DihedralGroup.nat_card]
  have c8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  refine ⟨⟨cD, cQ⟩, ⟨nD, nQ⟩, ⟨six r (by decide) (by decide) (by decide),
    six a (by decide) (by decide) (by decide), by decide, by decide⟩, zD, zQ, qD, qQ,
    ⟨ordD r 3 ((zD _).mpr (.inr rfl)) (by rw [zD]; decide),
      ordD s 2 ((zD _).mpr (.inl (by decide))) (by rw [zD]; decide), invD⟩,
    ⟨ordQ a 3 ((zQ _).mpr (.inr rfl)) (by rw [zQ]; decide),
      ordQ b 2 ((zQ _).mpr (.inr (by decide))) (by rw [zQ]; decide), invQ⟩,
    noniso, ⟨pow2 s (by decide) (by decide), pow2 (r ^ 3 * s) (by decide) (by decide),
      pow4 b (by decide) (by decide), pow4 (a ^ 3 * b) (by decide) (by decide)⟩,
    ⟨oD, oQ, c4, c8, quotient_of_hom _ s4 k4, quotient_of_hom _ s8 k8,
      not_iso_of_card_sq (by decide)⟩, ?_, ?_⟩
  · intro G H _ _ e
    refine ⟨QuotientGroup.congr (center G) (center H) e ?_⟩
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_center_iff]
      intro g
      obtain ⟨g', rfl⟩ := e.surjective g
      change e g' * e x = e x * e g'
      rw [← map_mul, ← map_mul, mem_center_iff.mp hx]
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [SetLike.mem_coe, mem_center_iff]
      intro g
      apply e.injective
      rw [map_mul, map_mul, e.apply_symm_apply, mem_center_iff.mp hy]
  · intro h
    obtain ⟨e1⟩ := qD
    obtain ⟨e2⟩ := qQ
    obtain ⟨e⟩ := h (DihedralGroup 6) (QuaternionGroup 3) nD nQ (cD.trans cQ.symm)
      ⟨e1.trans e2.symm⟩
    exact noniso.false e

end Arche.Lessons.Sol.First.B04
