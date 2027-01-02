import Arche.Lessons.PGroups.ExtraspecialSymplecticForm

/-!
# A maximal abelian subgroup of an extraspecial group sits half way

Commutation pairs `G / A` with `A / Z`, and each of the two embeds in the homomorphisms from the
other to `Z`. An elementary abelian group has as many homomorphisms to `Z` as it has elements.
-/

namespace Arche.Lessons.PGroups.ExtraspecialMaximalAbelian

open Subgroup Module CentralProducts ClassTwoCommutators
open scoped commutatorElement

/-- An elementary abelian group `E` has exactly `|E|` homomorphisms to a group of order `p`: they are
the linear maps from a space of dimension `k` to a line. -/
theorem card_hom_of_comm {p : ℕ} [hp : Fact p.Prime] {E C : Type*} [CommGroup E] [Finite E]
    [CommGroup C] (hE : ∀ a : E, a ^ p = 1) (hC : Nat.card C = p) :
    Nat.card (E →* C) = Nat.card E := by
  have : Finite C := Nat.finite_of_card_ne_zero (hC ▸ hp.out.ne_zero)
  let _ : Module (ZMod p) (Additive E) := AddCommGroup.zmodModule (n := p) hE
  have pC : ∀ c : C, c ^ p = 1 := fun c => by rw [← hC]; exact pow_card_eq_one'
  let _ : Module (ZMod p) (Additive C) := AddCommGroup.zmodModule (n := p) pC
  have : Finite (Additive E) := inferInstanceAs (Finite E)
  have : Finite (Additive C) := inferInstanceAs (Finite C)
  have : FiniteDimensional (ZMod p) (Additive E) := Module.Finite.of_finite
  have : FiniteDimensional (ZMod p) (Additive C) := Module.Finite.of_finite
  have cE : Nat.card E = p ^ finrank (ZMod p) (Additive E) := by
    rw [Nat.card_congr (Additive.ofMul (α := E)), Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  have cC : Nat.card C = p ^ finrank (ZMod p) (Additive C) := by
    rw [Nat.card_congr (Additive.ofMul (α := C)), Module.natCard_eq_pow_finrank (K := ZMod p),
      Nat.card_zmod]
  have one : finrank (ZMod p) (Additive C) = 1 :=
    Nat.pow_right_injective hp.out.two_le (by simpa [hC] using cC.symm)
  let e : (E →* C) ≃ (Additive E →ₗ[ZMod p] Additive C) :=
    MonoidHom.toAdditive.trans
      { toFun := fun f => f.toZModLinearMap p
        invFun := fun f => f.toAddMonoidHom
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have : FiniteDimensional (ZMod p) (Additive E →ₗ[ZMod p] Additive C) := inferInstance
  rw [Nat.card_congr e, Module.natCard_eq_pow_finrank (K := ZMod p), Module.finrank_linearMap, one,
    mul_one, Nat.card_zmod, cE]

theorem card_hom {p : ℕ} [hp : Fact p.Prime] {E C : Type*} [Group E] [Finite E] [CommGroup C]
    (hE : FrattiniByHyperplanes.IsElementaryAbelian p E) (hC : Nat.card C = p) :
    Nat.card (E →* C) = Nat.card E :=
  letI : CommGroup E := { (inferInstance : Group E) with mul_comm := hE.1 }
  card_hom_of_comm hE.2 hC

variable {G : Type*} [Group G] {p : ℕ}

/-- `A` is a maximal abelian subgroup: abelian, and no abelian subgroup contains it strictly. -/
def IsMaximalAbelian (A : Subgroup G) : Prop :=
  Maximal (fun B : Subgroup G => ∀ x ∈ B, ∀ y ∈ B, x * y = y * x) A

/-- Step 1: a maximal abelian subgroup is its own centraliser. -/
theorem mem_of_commutes {A : Subgroup G} (hA : IsMaximalAbelian A) {g : G}
    (hg : ∀ a ∈ A, a * g = g * a) : g ∈ A := by
  have hc : ∀ x ∈ closure (insert g (A : Set G)), ∀ y ∈ closure (insert g (A : Set G)),
      x * y = y * x := by
    have hs : ∀ x ∈ insert g (A : Set G), ∀ y ∈ insert g (A : Set G), x * y = y * x := by
      rintro x (rfl | hx) y (rfl | hy)
      · rfl
      · exact (hg y hy).symm
      · exact hg x hx
      · exact hA.prop x hx y hy
    intro x hx y hy
    have := isMulCommutative_closure (k := insert g (A : Set G)) fun x hx y hy _ => hs x hx y hy
    exact setLike_mul_comm hx hy
  exact hA.le_of_ge hc (fun a ha => subset_closure (Or.inr ha)) (subset_closure (Or.inl rfl))

/-- The centre as a commutative group. -/
local instance : CommGroup (center G) :=
  { (inferInstance : Group (center G)) with
    mul_comm := fun a b => Subtype.ext (mem_center_iff.1 b.2 a) }

section Pairings

variable (h : IsExtraspecial p G) (A : Subgroup G)

/-- `[a, g]` as an element of `Z`. -/
def com (a g : G) : center G :=
  ⟨⁅a, g⁆, h.derived.le (commutator_mem_commutator (mem_top a) (mem_top g))⟩

theorem com_left (a b g : G) : com h (a * b) g = com h a g * com h b g :=
  Subtype.ext (mul_left h.derived.le a b g)

theorem com_right (a g k : G) : com h a (g * k) = com h a g * com h a k :=
  Subtype.ext (mul_right h.derived.le a g k)

theorem com_eq_one {a g : G} : com h a g = 1 ↔ a * g = g * a :=
  Subtype.ext_iff.trans commutatorElement_eq_one_iff_mul_comm

/-- Step 3: `ψ_g(aZ) = [a, g]`, a homomorphism in `aZ` and in `g`. -/
def psi : G →* (A ⧸ (center G).subgroupOf A →* center G) where
  toFun g := QuotientGroup.lift _ (MonoidHom.mk' (fun a : A => com h a g) fun a b => com_left h a b g)
    fun a ha => (com_eq_one h).2 (mem_center_iff.1 (mem_subgroupOf.1 ha) g).symm
  map_one' := by
    ext a; exact congrArg Subtype.val ((com_eq_one h).2 (by simp) : com h a 1 = 1)
  map_mul' g k := by
    ext a; exact congrArg Subtype.val (com_right h a g k)

/-- Step 4: `χ_a(gA) = [a, g]`, a homomorphism in `gA` and in `a`. -/
def chi [A.Normal] (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) : A →* (G ⧸ A →* center G) where
  toFun a := QuotientGroup.lift _ (MonoidHom.mk' (fun g : G => com h a g) fun g k => com_right h a g k)
    fun g hg => (com_eq_one h).2 (hA a a.2 g hg)
  map_one' := by
    ext g; exact congrArg Subtype.val ((com_eq_one h).2 (by simp) : com h 1 g = 1)
  map_mul' a b := by
    ext g; exact congrArg Subtype.val (com_left h a b g)

theorem ker_psi (hA : IsMaximalAbelian A) : (psi h A).ker = A := by
  ext g
  rw [MonoidHom.mem_ker]
  refine ⟨fun hg => mem_of_commutes hA fun a ha => (com_eq_one h).1 ?_, fun hg => ?_⟩
  · exact DFunLike.congr_fun hg ((⟨a, ha⟩ : A) : A ⧸ (center G).subgroupOf A)
  · ext a
    exact congrArg Subtype.val ((com_eq_one h).2 (hA.prop a a.2 g hg) : com h a g = 1)

theorem ker_chi [A.Normal] (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) :
    (chi h A hA).ker = (center G).subgroupOf A := by
  ext a
  rw [MonoidHom.mem_ker, mem_subgroupOf, mem_center_iff]
  refine ⟨fun ha g => ((com_eq_one h).1 ?_).symm, fun ha => ?_⟩
  · exact DFunLike.congr_fun ha (g : G ⧸ A)
  · ext g
    exact congrArg Subtype.val ((com_eq_one h).2 (ha g).symm : com h a g = 1)

end Pairings

/-- grp.pgroups.extraspecial-symplectic-form.proof-duality-across-a-maximal-abelian-subgroup, for
grp.pgroups.extraspecial-order-and-maximal-abelian-size: a maximal abelian subgroup `A` of an
extraspecial group contains the centre, and `|G/A| = |A/Z(G)| = p ^ n` with `n ≥ 1`, so that
`|G| = p ^ (1 + 2n)` and `|A| = p ^ (n + 1)`. Such subgroups exist. -/
theorem maximalAbelian [hp : Fact p.Prime] (h : IsExtraspecial p G) :
    (∃ A : Subgroup G, IsMaximalAbelian A) ∧
    ∀ A : Subgroup G, IsMaximalAbelian A → center G ≤ A ∧ ∃ n, 1 ≤ n ∧
      Nat.card (G ⧸ A) = p ^ n ∧ Nat.card (A ⧸ (center G).subgroupOf A) = p ^ n ∧
      Nat.card G = p ^ (1 + 2 * n) ∧ Nat.card A = p ^ (n + 1) := by
  have := h.finite
  constructor
  · exact (Set.toFinite {B : Subgroup G | ∀ x ∈ B, ∀ y ∈ B, x * y = y * x}).exists_maximal
      ⟨⊥, fun x hx y hy => by rw [mem_bot.1 hx, mem_bot.1 hy]⟩
  intro A hA
  -- Step 1
  have ZA : center G ≤ A := fun g hg => mem_of_commutes hA fun a _ => mem_center_iff.1 hg a
  refine ⟨ZA, ?_⟩
  -- Step 2
  have nA : A.Normal := ⟨fun a ha g => by
    have : ⁅g, a⁆ * a ∈ A := mul_mem (ZA (com h g a).2) ha
    simpa [commutatorElement_def] using this⟩
  have e1 : FrattiniByHyperplanes.IsElementaryAbelian p (G ⧸ A) := by
    refine (FrattiniByHyperplanes.quotient_iff A).2 ?_
    refine le_trans (le_of_eq ?_) ZA
    rw [← h.frattini, (FrattiniByHyperplanes.frattiniOfPGroup h.pGroup).1]; rfl
  have e2 : FrattiniByHyperplanes.IsElementaryAbelian p (A ⧸ (center G).subgroupOf A) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩
      exact congrArg _ (Subtype.ext (hA.prop a a.2 b b.2) : a * b = b * a)
    · rintro ⟨a⟩
      exact (QuotientGroup.eq_one_iff (a ^ p)).2
        (mem_subgroupOf.2 (ExtraspecialSymplecticForm.pow_mem_center h (a : G)))
  -- Steps 3 and 4
  have l1 : Nat.card (G ⧸ A) ≤ Nat.card (A ⧸ (center G).subgroupOf A) := by
    have : Finite (A ⧸ (center G).subgroupOf A →* center G) :=
      Finite.of_injective _ DFunLike.coe_injective
    rw [← card_hom e2 h.card]
    calc Nat.card (G ⧸ A) = (psi h A).ker.index := by rw [ker_psi h A hA]; rfl
      _ = Nat.card (psi h A).range := index_ker _
      _ ≤ _ := Nat.card_le_card_of_injective _ Subtype.val_injective
  have l2 : Nat.card (A ⧸ (center G).subgroupOf A) ≤ Nat.card (G ⧸ A) := by
    have : Finite (G ⧸ A →* center G) := Finite.of_injective _ DFunLike.coe_injective
    rw [← card_hom e1 h.card]
    calc Nat.card (A ⧸ (center G).subgroupOf A) = (chi h A hA.prop).ker.index := by
          rw [ker_chi h A hA.prop]; rfl
      _ = Nat.card (chi h A hA.prop).range := index_ker _
      _ ≤ _ := Nat.card_le_card_of_injective _ Subtype.val_injective
  -- Step 5
  have eq := le_antisymm l1 l2
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 (h.pGroup.to_quotient A)
  have cZ : Nat.card ((center G).subgroupOf A) = p := by
    rw [← h.card]; exact Nat.card_congr (subgroupOfEquivOfLe ZA).toEquiv
  have cA : Nat.card A = p ^ (n + 1) := by
    rw [card_eq_card_quotient_mul_card_subgroup ((center G).subgroupOf A), ← eq, hn, cZ, pow_succ]
  have cG : Nat.card G = p ^ (1 + 2 * n) := by
    rw [card_eq_card_quotient_mul_card_subgroup A, hn, cA]; ring
  refine ⟨n, ?_, hn, eq ▸ hn, cG, cA⟩
  by_contra hn0
  obtain rfl : n = 0 := by omega
  have top : center G = ⊤ := eq_top_of_card_eq _ (by rw [h.card, cG]; simp)
  have bot : center G = ⊥ := by
    rw [← h.derived, eq_bot_iff, _root_.commutator_def, Subgroup.commutator_le]
    exact fun x _ y _ => mem_bot.2
      (commutatorElement_eq_one_iff_mul_comm.2 (mem_center_iff.1 (top ▸ mem_top y) x))
  have c := h.card
  rw [bot, card_bot] at c
  exact hp.out.one_lt.ne c

end Arche.Lessons.PGroups.ExtraspecialMaximalAbelian
