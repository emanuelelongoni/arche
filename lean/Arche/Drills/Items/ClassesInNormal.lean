import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace Arche.Drills.Items.ClassesInNormal

/-!
Certificates for the drills of
`library/drills/dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup.yaml`.

The points `1, 2, 3, …` of a drill are `0, 1, 2, …` here. A product of permutations is read from the
right, as in the reading. `ncard` is the number of elements of a set.
-/

open MulAction Equiv Equiv.Perm

section General

variable {G : Type*} [Group G]

/-- The conjugacy class of `x`: all `gxg⁻¹`. -/
def cls (x : G) : Set G := {y | ∃ g : G, y = g * x * g⁻¹}

/-- The conjugates of `x` by elements of the subgroup `N`. For `x` in `N` this is the class of `x`
in the group `N`. -/
def ncls (N : Subgroup G) (x : G) : Set G := {y | ∃ n ∈ N, y = n * x * n⁻¹}

/-- The pieces: the classes of `N` that lie in the class of `x` in `G`. -/
def pieces (N : Subgroup G) (x : G) : Set (Set G) := {C | ∃ y ∈ cls x, C = ncls N y}

theorem self_mem_ncls (N : Subgroup G) (x : G) : x ∈ ncls N x := ⟨1, N.one_mem, by simp⟩

theorem ncls_eq {N : Subgroup G} {x y : G} (h : y ∈ ncls N x) : ncls N y = ncls N x := by
  obtain ⟨n, hn, rfl⟩ := h
  ext z
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m * n, N.mul_mem hm hn, by group⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m * n⁻¹, N.mul_mem hm (N.inv_mem hn), by group⟩

/-- For `x` in `N`, the set `ncls N x` is the conjugacy class of `x` in the group `N`. -/
theorem ncls_eq_image (N : Subgroup G) (x : N) : ncls N (x : G) = Subtype.val '' cls x := by
  ext y
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨⟨n, hn⟩ * x * ⟨n, hn⟩⁻¹, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, n.2, rfl⟩

/-- Two conjugates of `x` lie in the same piece exactly when the conjugating elements lie in the same
left coset of `N C(x)`. -/
theorem same_piece {N : Subgroup G} [N.Normal] (x g h : G) :
    ncls N (g * x * g⁻¹) = ncls N (h * x * h⁻¹) ↔ g⁻¹ * h ∈ N ⊔ Subgroup.centralizer {x} := by
  constructor
  · intro e
    obtain ⟨n, hn, hx⟩ : h * x * h⁻¹ ∈ ncls N (g * x * g⁻¹) := e ▸ self_mem_ncls N _
    have hc : (n * g)⁻¹ * h ∈ Subgroup.centralizer {x} := by
      rw [Subgroup.mem_centralizer_singleton_iff]
      have h1 : h * x = n * (g * x * g⁻¹) * n⁻¹ * h := by rw [← hx]; group
      calc (n * g)⁻¹ * h * x = (n * g)⁻¹ * (h * x) := by group
        _ = x * ((n * g)⁻¹ * h) := by rw [h1]; group
    have hn' : g⁻¹ * n * g ∈ N := by
      simpa using ‹N.Normal›.conj_mem n hn g⁻¹
    have e2 : g⁻¹ * h = g⁻¹ * n * g * ((n * g)⁻¹ * h) := by group
    rw [e2]
    exact Subgroup.mul_mem_sup hn' hc
  · intro e
    obtain ⟨m, hm, c, hc, e⟩ := Subgroup.mem_sup_of_normal_left.1 e
    rw [Subgroup.mem_centralizer_singleton_iff] at hc
    refine (ncls_eq ⟨g * m * g⁻¹, ‹N.Normal›.conj_mem m hm g, ?_⟩).symm
    have e2 : h = g * m * c := by rw [mul_assoc, e]; group
    rw [e2]
    calc g * m * c * x * (g * m * c)⁻¹ = g * m * (c * x) * c⁻¹ * m⁻¹ * g⁻¹ := by group
      _ = _ := by rw [hc]; group

/-- There are `[G : N C(x)]` pieces. -/
theorem pieces_index (N : Subgroup G) [N.Normal] (x : G) :
    (pieces N x).ncard = (N ⊔ Subgroup.centralizer {x}).index := by
  let f : G ⧸ (N ⊔ Subgroup.centralizer {x}) → pieces N x :=
    Quotient.lift (fun g : G => ⟨ncls N (g * x * g⁻¹), _, ⟨g, rfl⟩, rfl⟩) (by
      intro g h e
      exact Subtype.ext ((same_piece x g h).2 (QuotientGroup.leftRel_apply.1 e)))
  have hf : Function.Bijective f := by
    constructor
    · intro p q
      induction p using QuotientGroup.induction_on with | H g =>
      induction q using QuotientGroup.induction_on with | H h =>
      intro e
      exact QuotientGroup.eq.2 ((same_piece x g h).1 (congrArg Subtype.val e))
    · rintro ⟨_, _, ⟨g, rfl⟩, rfl⟩
      exact ⟨(g : G ⧸ _), rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective f hf)]
  rfl

/-- All pieces have the same size. -/
theorem piece_size {N : Subgroup G} [N.Normal] {x y : G} (h : y ∈ cls x) :
    (ncls N y).ncard = (ncls N x).ncard := by
  obtain ⟨g, rfl⟩ := h
  have e : ncls N (g * x * g⁻¹) = MulAut.conj g '' ncls N x := by
    ext z
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨_, ⟨g⁻¹ * n * g, by simpa using ‹N.Normal›.conj_mem n hn g⁻¹, rfl⟩, ?_⟩
      simp [mul_assoc]
    · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
      exact ⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n hn g, by simp [mul_assoc]⟩
  rw [e, Set.ncard_image_of_injective _ (MulAut.conj g).injective]

/-- The number of pieces times their size is the size of the class. -/
theorem pieces_mul [Finite G] (N : Subgroup G) [N.Normal] (x : G) :
    (pieces N x).ncard * (ncls N x).ncard = (cls x).ncard := by
  classical
  let f : cls x → pieces N x := fun y => ⟨ncls N y, y, y.2, rfl⟩
  have fib : ∀ C : pieces N x, Nat.card {y // f y = C} = (ncls N x).ncard := by
    rintro ⟨_, y, hy, rfl⟩
    rw [← piece_size hy, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun z => ⟨z.1.1, ?_⟩
        invFun := fun z => ⟨⟨z.1, ?_⟩, ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · have h : ncls N z.1.1 = ncls N y := congrArg Subtype.val z.2
      exact h.subset (self_mem_ncls N _)
    · obtain ⟨g, rfl⟩ := hy
      obtain ⟨n, -, hn⟩ := z.2
      exact ⟨n * g, by rw [hn]; group⟩
    · exact Subtype.ext (ncls_eq z.2)
  have := Fintype.ofFinite (pieces N x)
  rw [← Nat.card_coe_set_eq (cls x), ← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [fib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- If the index of `N` is a prime `p`, no subgroup lies strictly between `N` and `G`. -/
theorem nothing_between {N : Subgroup G} {p : ℕ} (hp : p.Prime) (hN : N.index = p) (K : Subgroup G)
    (h : N ≤ K) : K = N ∨ K = ⊤ := by
  have e := Subgroup.relIndex_mul_index h
  rw [hN] at e
  rcases (Nat.dvd_prime hp).1 (Dvd.intro_left _ e) with h1 | h1
  · exact Or.inr (Subgroup.index_eq_one.1 h1)
  · left
    rw [h1] at e
    have : N.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right hp.pos (e.trans (one_mul p).symm)
    exact le_antisymm (Subgroup.relIndex_eq_one.1 this) h

/-- If the index of `N` is a prime `p`, there is one piece if some element outside `N` commutes with
`x`, and there are `p` pieces if none does. -/
theorem one_or_prime {N : Subgroup G} [N.Normal] {p : ℕ} (hp : p.Prime) (hN : N.index = p) (x : G) :
    ((∃ g, g ∉ N ∧ g * x = x * g) → (pieces N x).ncard = 1) ∧
    ((¬ ∃ g, g ∉ N ∧ g * x = x * g) → (pieces N x).ncard = p) := by
  rw [pieces_index]
  constructor
  · rintro ⟨g, hg, hc⟩
    rcases nothing_between hp hN _ (le_sup_left (b := Subgroup.centralizer {x})) with h | h
    · exact absurd (h ▸ (le_sup_right (a := N)) (Subgroup.mem_centralizer_singleton_iff.2 hc)) hg
    · rw [h, Subgroup.index_top]
  · intro h
    rw [sup_eq_left.2, hN]
    intro g hg
    by_contra hn
    exact h ⟨g, hn, Subgroup.mem_centralizer_singleton_iff.1 hg⟩

/-- The size of a class divides the order of a finite group. -/
theorem class_dvd [Finite G] (x : G) : (cls x).ncard ∣ Nat.card G := by
  have h := pieces_mul (⊥ : Subgroup G) x
  have h1 : (ncls (⊥ : Subgroup G) x).ncard = 1 := by
    rw [Set.ncard_eq_one]
    refine ⟨x, Set.eq_singleton_iff_unique_mem.2 ⟨self_mem_ncls _ x, ?_⟩⟩
    rintro _ ⟨n, hn, rfl⟩
    rw [Subgroup.mem_bot.1 hn]
    simp
  rw [h1, mul_one, pieces_index] at h
  exact h ▸ Subgroup.index_dvd_card _

/-- The powers of an element with `a ^ n = 1`. -/
theorem mem_zpowers_iff {a : G} (n : ℕ) [NeZero n] (h : a ^ n = 1) (y : G) :
    y ∈ Subgroup.zpowers a ↔ ∃ k : Fin n, y = a ^ (k : ℕ) := by
  constructor
  · rintro ⟨k, rfl⟩
    have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
    have h0 := Int.emod_nonneg k hn
    have h1 := Int.emod_lt_of_pos k (b := n) (by have := NeZero.pos n; omega)
    refine ⟨⟨(k % n).toNat, by omega⟩, ?_⟩
    change a ^ k = _
    rw [← zpow_natCast, Int.toNat_of_nonneg h0]
    conv_lhs => rw [← Int.emod_add_mul_ediv k n, zpow_add, zpow_mul, zpow_natCast, h, one_zpow,
      mul_one]
  · rintro ⟨k, rfl⟩
    exact ⟨(k : ℕ), zpow_natCast _ _⟩

/-- If `g` turns `x` into `x⁻¹`, then `g²` commutes with `x`, and if the order of `g` is odd, `g`
too. -/
theorem turn {g x : G} (h : g * x * g⁻¹ = x⁻¹) :
    Commute (g ^ 2) x ∧ (Odd (orderOf g) → Commute g x) := by
  have h2 : Commute (g ^ 2) x := by
    have : g ^ 2 * x * (g ^ 2)⁻¹ = x := by
      calc g ^ 2 * x * (g ^ 2)⁻¹ = g * (g * x * g⁻¹) * g⁻¹ := by simp [pow_two, mul_assoc]
        _ = g * x⁻¹ * g⁻¹ := by rw [h]
        _ = (g * x * g⁻¹)⁻¹ := by group
        _ = x := by rw [h, inv_inv]
    exact mul_inv_eq_iff_eq_mul.1 this
  refine ⟨h2, ?_⟩
  rintro ⟨k, hk⟩
  have e : g = (g ^ 2) ^ (k + 1) := by
    rw [← pow_mul, show 2 * (k + 1) = orderOf g + 1 by omega, pow_succ, pow_orderOf_eq_one,
      one_mul]
  rw [e]
  exact h2.pow_left _

end General

/-- Count a set of a finite type by going through the type. -/
theorem count {α : Type*} [Fintype α] (s : Set α) (p : α → Prop) [DecidablePred p] (n : ℕ)
    (h : ∀ a, a ∈ s ↔ p a) (hn : (Finset.univ.filter p).card = n) : s.ncard = n := by
  have : s = ((Finset.univ.filter p : Finset α) : Set α) := by
    ext a
    simp [h]
  rw [this, Set.ncard_coe_finset, hn]

/-! ### Equal pieces -/

/-- The orbits of a normal subgroup of a transitive group have the same size, and it divides the
number of points. -/
theorem orbits_equal {G X : Type*} [Group G] [MulAction G X] [IsPretransitive G X] [Finite X]
    (N : Subgroup G) [N.Normal] (x : X) :
    (∀ y : X, (orbit N y).ncard = (orbit N x).ncard) ∧ (orbit N x).ncard ∣ Nat.card X := by
  classical
  have same : ∀ y : X, (orbit N y).ncard = (orbit N x).ncard := by
    intro y
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    have e : orbit N (g • x) = (fun z => g • z) '' orbit N x := by
      ext z
      constructor
      · rintro ⟨⟨n, hn⟩, rfl⟩
        refine ⟨_, ⟨⟨g⁻¹ * n * g, by simpa using ‹N.Normal›.conj_mem n hn g⁻¹⟩, rfl⟩, ?_⟩
        change g • (g⁻¹ * n * g) • x = n • g • x
        simp only [← mul_smul]
        group
      · rintro ⟨_, ⟨⟨n, hn⟩, rfl⟩, rfl⟩
        refine ⟨⟨g * n * g⁻¹, ‹N.Normal›.conj_mem n hn g⟩, ?_⟩
        change (g * n * g⁻¹) • g • x = g • n • x
        simp only [← mul_smul]
        group
    rw [e, Set.ncard_image_of_injective _ (MulAction.injective g)]
  refine ⟨same, ?_⟩
  have := Fintype.ofFinite (orbitRel.Quotient N X)
  rw [Nat.card_congr (selfEquivSigmaOrbits N X), Nat.card_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  exact (Nat.card_coe_set_eq _).trans (same _) ▸ dvd_rfl

/-- Drill `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup/sizes-of-orbits`. If a group
acts transitively on `12` points, all orbits of a normal subgroup have the same size, which divides
`12`; so it is not `5` and not `8`. The sizes `1`, `6` and `12` occur: let the residues modulo `12` act
on themselves by addition, and take the subgroups `{0}`, `{0, 2, 4, 6, 8, 10}` and the whole group. Each
of their orbits has as many points as the subgroup has elements. -/
theorem sizes_of_orbits :
    (∀ (G X : Type*) [Group G] [MulAction G X] [IsPretransitive G X] (N : Subgroup G) [N.Normal],
      Nat.card X = 12 → ∀ x : X, (∀ y : X, (orbit N y).ncard = (orbit N x).ncard) ∧
        (orbit N x).ncard ∣ 12 ∧ (orbit N x).ncard ≠ 5 ∧ (orbit N x).ncard ≠ 8) ∧
    (IsPretransitive (Multiplicative (ZMod 12)) (ZMod 12) ∧ Nat.card (ZMod 12) = 12 ∧
      (∀ g x : ZMod 12, Multiplicative.ofAdd g • x = g + x) ∧
      ∃ A B C : Subgroup (Multiplicative (ZMod 12)),
        (A.Normal ∧ B.Normal ∧ C.Normal) ∧
        ((∀ g, .ofAdd g ∈ A ↔ g = 0) ∧ (∀ g, .ofAdd g ∈ B ↔ g ∈ ({0, 2, 4, 6, 8, 10} : Finset _)) ∧
          C = ⊤) ∧
        (Nat.card A = 1 ∧ Nat.card B = 6 ∧ Nat.card C = 12) ∧
        ∀ x : ZMod 12, (orbit A x).ncard = 1 ∧ (orbit B x).ncard = 6 ∧ (orbit C x).ncard = 12) := by
  constructor
  · intro G X _ _ _ N _ h x
    have := Nat.finite_of_card_ne_zero (α := X) (by omega)
    obtain ⟨h1, h2⟩ := orbits_equal N x
    rw [h] at h2
    refine ⟨h1, h2, fun e => ?_, fun e => ?_⟩ <;> rw [e] at h2 <;> revert h2 <;> decide
  · have free : ∀ (N : Subgroup (Multiplicative (ZMod 12))) (x : ZMod 12),
        (orbit N x).ncard = Nat.card N := by
      intro N x
      rw [← Nat.card_coe_set_eq]
      refine (Nat.card_congr (Equiv.ofBijective (fun n : N => ⟨n • x, mem_orbit x n⟩) ⟨?_, ?_⟩)).symm
      · intro n m e
        have : n.1.toAdd + x = m.1.toAdd + x := congrArg Subtype.val e
        exact Subtype.ext (Multiplicative.toAdd.injective (add_right_cancel this))
      · rintro ⟨_, n, rfl⟩
        exact ⟨n, rfl⟩
    have hB : ∀ g, g ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 12)) ↔
        g.toAdd ∈ ({0, 2, 4, 6, 8, 10} : Finset _) := by
      intro g
      rw [mem_zpowers_iff 6 (by decide)]
      revert g
      decide
    have cA : Nat.card (⊥ : Subgroup (Multiplicative (ZMod 12))) = 1 := Subgroup.card_bot
    have cB : Nat.card (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 12))) = 6 :=
      count (α := Multiplicative (ZMod 12)) _ _ 6 hB (by decide)
    have cC : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 12))) = 12 := by
      rw [Subgroup.card_top, Nat.card_eq_fintype_card]
      decide
    refine ⟨⟨fun x y => ⟨Multiplicative.ofAdd (y - x), sub_add_cancel y x⟩⟩, Nat.card_zmod 12, fun _ _ => rfl,
      ⊥, Subgroup.zpowers (.ofAdd 2), ⊤, ⟨inferInstance, inferInstance, inferInstance⟩,
      ⟨fun g => Subgroup.mem_bot, fun g => hB (.ofAdd g), rfl⟩, ⟨cA, cB, cC⟩, fun x => ?_⟩
    rw [free, free, free]
    exact ⟨cA, cB, cC⟩

/-! ### How many pieces -/

/-- The subgroup `V` of `S₄`: the even permutations whose square is `e`. -/
def V : Subgroup (Perm (Fin 4)) where
  carrier := {g | g * g = 1 ∧ sign g = 1}
  one_mem' := by simp
  mul_mem' := by
    change ∀ {a b : Perm (Fin 4)}, (a * a = 1 ∧ sign a = 1) → (b * b = 1 ∧ sign b = 1) →
      (a * b * (a * b) = 1 ∧ sign (a * b) = 1)
    decide +kernel
  inv_mem' := by
    change ∀ {a : Perm (Fin 4)}, (a * a = 1 ∧ sign a = 1) → (a⁻¹ * a⁻¹ = 1 ∧ sign a⁻¹ = 1)
    decide +kernel

theorem mem_V (g : Perm (Fin 4)) : g ∈ V ↔ g * g = 1 ∧ sign g = 1 := Iff.rfl

instance : V.Normal := ⟨by
  change ∀ a : Perm (Fin 4), (a * a = 1 ∧ sign a = 1) → ∀ g : Perm (Fin 4),
    (g * a * g⁻¹ * (g * a * g⁻¹) = 1 ∧ sign (g * a * g⁻¹) = 1)
  decide +kernel⟩

/-- Drill `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup/count-the-pieces`. The class
of `(1 2)(3 4)` in `S₄` falls into `3` classes of `V` and is `1` class of `A₄`; the class of `(1 2 3)`
in `S₃` falls into `2` classes of `A₃`. The three subgroups are normal and contain the element. The
groups `V` and `A₃` are abelian. The class of `(1 2)(3 4)` in `S₄` and in `A₄` consists of the three
elements of `V` except `e`; `(1 2)` lies outside `A₄` and commutes with it. In `S₃` the class of
`(1 2 3)` consists of this element and `(1 3 2)`. -/
theorem count_the_pieces :
    let x : Perm (Fin 4) := c[0, 1] * c[2, 3]
    let y : Perm (Fin 3) := c[0, 1, 2]
    ((pieces V x).ncard = 3 ∧ (pieces (alternatingGroup (Fin 4)) x).ncard = 1 ∧
      (pieces (alternatingGroup (Fin 3)) y).ncard = 2) ∧
    ((V : Set (Perm (Fin 4))) = {1, c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} ∧
      V.Normal ∧ (alternatingGroup (Fin 4)).Normal ∧ (alternatingGroup (Fin 3)).Normal ∧
      x ∈ V ∧ x ∈ alternatingGroup (Fin 4) ∧ y ∈ alternatingGroup (Fin 3)) ∧
    ((∀ a ∈ V, ∀ b ∈ V, a * b = b * a) ∧
      ∀ a ∈ alternatingGroup (Fin 3), ∀ b ∈ alternatingGroup (Fin 3), a * b = b * a) ∧
    (cls x = {c[0, 1] * c[2, 3], c[0, 2] * c[1, 3], c[0, 3] * c[1, 2]} ∧
      ncls (alternatingGroup (Fin 4)) x = cls x ∧
      c[0, 1] ∉ alternatingGroup (Fin 4) ∧ c[0, 1] * x = x * c[0, 1]) ∧
    cls y = {c[0, 1, 2], c[0, 2, 1]} := by
  intro x y
  have c1 : (cls x).ncard = 3 :=
    count _ (fun z => ∃ g : Perm (Fin 4), z = g * x * g⁻¹) _ (fun _ => Iff.rfl) (by decide +kernel)
  have c2 : (cls y).ncard = 2 :=
    count _ (fun z => ∃ g : Perm (Fin 3), z = g * y * g⁻¹) _ (fun _ => Iff.rfl) (by decide +kernel)
  have n1 : (ncls V x).ncard = 1 :=
    count _ (fun z => ∃ g : Perm (Fin 4), (g * g = 1 ∧ sign g = 1) ∧ z = g * x * g⁻¹) _
      (fun _ => Iff.rfl) (by decide +kernel)
  have n2 : (ncls (alternatingGroup (Fin 4)) x).ncard = 3 :=
    count _ (fun z => ∃ g : Perm (Fin 4), sign g = 1 ∧ z = g * x * g⁻¹) _
      (fun _ => Iff.rfl) (by decide +kernel)
  have n3 : (ncls (alternatingGroup (Fin 3)) y).ncard = 1 :=
    count _ (fun z => ∃ g : Perm (Fin 3), sign g = 1 ∧ z = g * y * g⁻¹) _
      (fun _ => Iff.rfl) (by decide +kernel)
  have p1 := pieces_mul V x
  have p2 := pieces_mul (alternatingGroup (Fin 4)) x
  have p3 := pieces_mul (alternatingGroup (Fin 3)) y
  rw [n1, c1] at p1
  rw [n2, c1] at p2
  rw [n3, c2] at p3
  refine ⟨⟨by omega, by omega, by omega⟩, ⟨?_, inferInstance, inferInstance, inferInstance,
    (mem_V x).2 (by decide), mem_alternatingGroup.2 (by decide), mem_alternatingGroup.2 (by decide)⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_, fun h => absurd (mem_alternatingGroup.1 h) (by decide), by decide⟩, ?_⟩
  · ext g
    change (g * g = 1 ∧ sign g = 1) ↔ g = 1 ∨ g = _ ∨ g = _ ∨ g = _
    revert g
    decide +kernel
  · simp only [mem_V]
    decide +kernel
  · simp only [mem_alternatingGroup]
    decide +kernel
  · ext g
    change (∃ k : Perm (Fin 4), g = k * x * k⁻¹) ↔ g = _ ∨ g = _ ∨ g = _
    revert g
    decide +kernel
  · refine Set.eq_of_subset_of_ncard_le ?_ (by rw [c1, n2]) (Set.toFinite _)
    rintro _ ⟨n, -, rfl⟩
    exact ⟨n, rfl⟩
  · ext g
    change (∃ k : Perm (Fin 3), g = k * y * k⁻¹) ↔ g = _ ∨ g = _
    revert g
    decide +kernel

/-- One element outside `N` that commutes with `x` does not in general keep the class whole: `(1 2)`
lies outside `V` and commutes with `(1 2)(3 4)`, whose class falls into three classes of `V`. So the
note of the pile "Whole or split" needs an index that is a prime. -/
theorem outside_is_not_enough :
    ∃ (N : Subgroup (Perm (Fin 4))) (x g : Perm (Fin 4)), N.Normal ∧ x ∈ N ∧ g ∉ N ∧
      g * x = x * g ∧ (pieces N x).ncard = 3 :=
  ⟨V, c[0, 1] * c[2, 3], c[0, 1], inferInstance, (mem_V _).2 (by decide),
    fun h => absurd ((mem_V _).1 h) (by decide), by decide, count_the_pieces.1.1⟩

/-! ### Whole or split -/

/-- The class of an even permutation of at least two points falls into two classes of the alternating
group exactly when no odd permutation commutes with it, and otherwise stays whole. -/
theorem split_iff {n : ℕ} (hn : 2 ≤ n) (x : Perm (Fin n)) :
    ((pieces (alternatingGroup (Fin n)) x).ncard = 2 ↔ ¬ ∃ g : Perm (Fin n), sign g = -1 ∧
      g * x = x * g) ∧
    ((pieces (alternatingGroup (Fin n)) x).ncard = 1 ↔ ∃ g : Perm (Fin n), sign g = -1 ∧
      g * x = x * g) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  have h := one_or_prime (N := alternatingGroup (Fin n)) Nat.prime_two
    alternatingGroup.index_eq_two x
  have odd : ∀ g : Perm (Fin n), g ∉ alternatingGroup (Fin n) ↔ sign g = -1 := by
    intro g
    rw [mem_alternatingGroup]
    rcases Int.units_eq_one_or (sign g) with e | e <;> rw [e] <;> decide
  simp only [odd] at h
  by_cases e : ∃ g : Perm (Fin n), sign g = -1 ∧ g * x = x * g
  · have := h.1 e
    simp [e, this]
  · have := h.2 e
    simp only [e, this]
    simp

/-- Drill `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup/which-classes-split`. All five
permutations are even. The classes of the first and the fourth fall into two classes of `A₈`; the
classes of the others stay one class. For every permutation the class falls into two exactly when no odd
permutation commutes with it. `(6 7)` commutes with the second; `(1 2 3 4)` is odd and commutes with
the third; `(1 4)(2 5)(3 6)` is odd, commutes with the last and exchanges its two cycles. Exactly the `15`
products of powers of its two cycles commute with the first, exactly its `7` powers with the fourth,
and all of these are even. -/
theorem which_classes_split :
    let A := alternatingGroup (Fin 8)
    let p : Perm (Fin 8) := c[0, 1, 2]
    let q : Perm (Fin 8) := c[3, 4, 5, 6, 7]
    let x₀ : Perm (Fin 8) := p * q
    let x₁ : Perm (Fin 8) := c[0, 1, 2, 3, 4]
    let x₂ : Perm (Fin 8) := c[0, 1, 2, 3] * c[4, 5, 6, 7]
    let x₃ : Perm (Fin 8) := c[0, 1, 2, 3, 4, 5, 6]
    let x₄ : Perm (Fin 8) := c[0, 1, 2] * c[3, 4, 5]
    let t : Perm (Fin 8) := c[0, 3] * c[1, 4] * c[2, 5]
    ((pieces A x₀).ncard = 2 ∧ (pieces A x₁).ncard = 1 ∧ (pieces A x₂).ncard = 1 ∧
      (pieces A x₃).ncard = 2 ∧ (pieces A x₄).ncard = 1) ∧
    (x₀ ∈ A ∧ x₁ ∈ A ∧ x₂ ∈ A ∧ x₃ ∈ A ∧ x₄ ∈ A) ∧
    (∀ x : Perm (Fin 8), (pieces A x).ncard = 2 ↔ ¬ ∃ g : Perm (Fin 8), sign g = -1 ∧
      g * x = x * g) ∧
    (sign (c[5, 6] : Perm (Fin 8)) = -1 ∧ c[5, 6] * x₁ = x₁ * c[5, 6]) ∧
    (sign (c[0, 1, 2, 3] : Perm (Fin 8)) = -1 ∧ c[0, 1, 2, 3] * x₂ = x₂ * c[0, 1, 2, 3]) ∧
    (sign t = -1 ∧ t * x₄ = x₄ * t ∧ t * c[0, 1, 2] * t⁻¹ = c[3, 4, 5] ∧
      t * c[3, 4, 5] * t⁻¹ = c[0, 1, 2]) ∧
    ({g | g * x₀ = x₀ * g} = {g | ∃ i j : ℕ, g = p ^ i * q ^ j} ∧
      {g | g * x₀ = x₀ * g}.ncard = 15 ∧ ∀ g, g * x₀ = x₀ * g → sign g = 1) ∧
    ({g | g * x₃ = x₃ * g} = {g | ∃ i : ℕ, g = x₃ ^ i} ∧
      {g | g * x₃ = x₃ * g}.ncard = 7 ∧ ∀ g, g * x₃ = x₃ * g → sign g = 1) := by
  intro A p q x₀ x₁ x₂ x₃ x₄ t
  have t0 : x₀.cycleType = {3, 5} := by decide +kernel
  have t3 : x₃.cycleType = {7} := by decide +kernel
  have cen : ∀ x : Perm (Fin 8), {g | g * x = x * g} = (Subgroup.centralizer {x} : Set _) :=
    fun x => Set.ext fun g => Subgroup.mem_centralizer_singleton_iff.symm
  have c0 : {g | g * x₀ = x₀ * g}.ncard = 15 := by
    rw [cen]
    refine (Equiv.Perm.nat_card_centralizer x₀).trans ?_
    rw [t0]
    decide
  have c3 : {g | g * x₃ = x₃ * g}.ncard = 7 := by
    rw [cen]
    refine (Equiv.Perm.nat_card_centralizer x₃).trans ?_
    rw [t3]
    decide
  have pq : p * q = q * p := by decide
  have sp : sign p = 1 := by decide
  have sq : sign q = 1 := by decide
  have s3 : sign x₃ = 1 := by decide
  have e0 : {g | g * x₀ = x₀ * g} = {g | ∃ i j : ℕ, g = p ^ i * q ^ j} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨i, j, rfl⟩
      have cp : Commute p x₀ := (Commute.refl p).mul_right pq
      have cq : Commute q x₀ := (show Commute q p from pq.symm).mul_right (Commute.refl q)
      exact (cp.pow_left i).mul_left (cq.pow_left j)
    · have inj : Function.Injective fun a : Fin 3 × Fin 5 => p ^ (a.1 : ℕ) * q ^ (a.2 : ℕ) := by
        decide +kernel
      have h : Set.range (fun a : Fin 3 × Fin 5 => p ^ (a.1 : ℕ) * q ^ (a.2 : ℕ)) ⊆
          {g | ∃ i j : ℕ, g = p ^ i * q ^ j} := by
        rintro _ ⟨a, rfl⟩
        exact ⟨_, _, rfl⟩
      have h2 := Set.ncard_le_ncard h (Set.toFinite _)
      rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
        Nat.card_eq_fintype_card] at h2
      rw [c0]
      exact h2
  have e3 : {g | g * x₃ = x₃ * g} = {g | ∃ i : ℕ, g = x₃ ^ i} := by
    symm
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · rintro _ ⟨i, rfl⟩
      exact (Commute.refl x₃).pow_left i
    · have inj : Function.Injective fun a : Fin 7 => x₃ ^ (a : ℕ) := by decide +kernel
      have h : Set.range (fun a : Fin 7 => x₃ ^ (a : ℕ)) ⊆ {g | ∃ i : ℕ, g = x₃ ^ i} := by
        rintro _ ⟨a, rfl⟩
        exact ⟨_, rfl⟩
      have h2 := Set.ncard_le_ncard h (Set.toFinite _)
      rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ,
        Nat.card_eq_fintype_card] at h2
      rw [c3]
      exact h2
  have v0 : ∀ g, g * x₀ = x₀ * g → sign g = 1 := by
    intro g hg
    obtain ⟨i, j, rfl⟩ := e0.subset hg
    rw [map_mul, map_pow, map_pow, sp, sq, one_pow, one_pow, one_mul]
  have v3 : ∀ g, g * x₃ = x₃ * g → sign g = 1 := by
    intro g hg
    obtain ⟨i, rfl⟩ := e3.subset hg
    rw [map_pow, s3, one_pow]
  have ne : (1 : ℤˣ) ≠ -1 := by decide
  have w1 : sign (c[5, 6] : Perm (Fin 8)) = -1 ∧ c[5, 6] * x₁ = x₁ * c[5, 6] := by decide
  have w2 : sign (c[0, 1, 2, 3] : Perm (Fin 8)) = -1 ∧
    c[0, 1, 2, 3] * x₂ = x₂ * c[0, 1, 2, 3] := by decide
  have w4 : sign t = -1 ∧ t * x₄ = x₄ * t ∧ t * c[0, 1, 2] * t⁻¹ = c[3, 4, 5] ∧
        t * c[3, 4, 5] * t⁻¹ = c[0, 1, 2] := by decide
  have h8 : 2 ≤ 8 := by decide
  refine ⟨⟨(split_iff h8 _).1.2 ?_, (split_iff h8 _).2.2 ⟨_, w1⟩, (split_iff h8 _).2.2 ⟨_, w2⟩,
    (split_iff h8 _).1.2 ?_, (split_iff h8 _).2.2 ⟨_, w4.1, w4.2.1⟩⟩,
    ⟨mem_alternatingGroup.2 (by decide), mem_alternatingGroup.2 (by decide),
      mem_alternatingGroup.2 (by decide), mem_alternatingGroup.2 (by decide),
      mem_alternatingGroup.2 (by decide)⟩, fun x => (split_iff h8 x).1,
    w1, w2, w4, ⟨e0, c0, v0⟩, e3, c3, v3⟩
  · rintro ⟨g, h1, h2⟩
    exact ne ((v0 g h2).symm.trans h1)
  · rintro ⟨g, h1, h2⟩
    exact ne ((v3 g h2).symm.trans h1)

/-! ### Affine maps of the residues modulo `p` -/

section Affine

variable {p : ℕ}

/-- The map `z ↦ az + b`. -/
def aff (a : (ZMod p)ˣ) (b : ZMod p) : Perm (ZMod p) := (Units.mulLeft a).trans (Equiv.addRight b)

theorem aff_apply (a : (ZMod p)ˣ) (b z : ZMod p) : aff a b z = a * z + b := rfl

/-- The maps `z ↦ az + b` with `a` in the group `U` of units and `b` arbitrary. -/
def Aff (U : Subgroup (ZMod p)ˣ) : Subgroup (Perm (ZMod p)) where
  carrier := {σ | ∃ a ∈ U, ∃ b, σ = aff a b}
  one_mem' := ⟨1, U.one_mem, 0, by ext z; simp [aff_apply]⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, rfl⟩ ⟨c, hc, d, rfl⟩
    refine ⟨a * c, U.mul_mem ha hc, a * d + b, Equiv.ext fun z => ?_⟩
    rw [mul_apply, aff_apply, aff_apply, aff_apply, Units.val_mul]
    ring
  inv_mem' := by
    rintro _ ⟨a, ha, b, rfl⟩
    refine ⟨a⁻¹, U.inv_mem ha, -(↑a⁻¹ * b), Equiv.ext fun z => ?_⟩
    rw [inv_eq_iff_eq, aff_apply, aff_apply, mul_add, ← mul_assoc, mul_neg, ← mul_assoc,
      Units.mul_inv]
    ring

theorem aff_inj {a c : (ZMod p)ˣ} {b d : ZMod p} (h : aff a b = aff c d) : a = c ∧ b = d := by
  have h0 := congrArg (fun σ => σ 0) h
  have h1 := congrArg (fun σ => σ 1) h
  simp only [aff_apply, mul_zero, zero_add, mul_one] at h0 h1
  rw [h0] at h1
  exact ⟨Units.ext (add_right_cancel h1), h0⟩

/-- There are `|U| · p` such maps. -/
theorem card_Aff (U : Subgroup (ZMod p)ˣ) : Nat.card (Aff U) = Nat.card U * p := by
  have h : Nat.card (U × ZMod p) = Nat.card (Aff U) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : U × ZMod p => ⟨aff x.1 x.2, x.1, x.1.2, x.2, rfl⟩) ⟨?_, ?_⟩)
    · rintro ⟨a, b⟩ ⟨c, d⟩ e
      obtain ⟨h1, h2⟩ := aff_inj (congrArg Subtype.val e)
      exact Prod.ext (Subtype.ext h1) h2
    · rintro ⟨_, a, ha, b, rfl⟩
      exact ⟨(⟨a, ha⟩, b), rfl⟩
  rw [← h, Nat.card_prod, Nat.card_zmod]

/-- Conjugation by `z ↦ az + b` turns `z ↦ z + 1` into `z ↦ z + a`. -/
theorem aff_conj (a : (ZMod p)ˣ) (b : ZMod p) :
    aff a b * aff 1 1 * (aff a b)⁻¹ = aff 1 a := by
  rw [mul_inv_eq_iff_eq_mul]
  ext z
  simp only [mul_apply, aff_apply, Units.val_one]
  ring

/-- The map `z ↦ z + 1` in the group `Aff U`. -/
def shift (U : Subgroup (ZMod p)ˣ) : Aff U := ⟨aff 1 1, 1, U.one_mem, 1, rfl⟩

/-- If one conjugates `z ↦ z + 1` in `Aff U` by the maps with `a` in `W ≤ U`, one gets `|W|`
elements. -/
theorem ncls_shift {U W : Subgroup (ZMod p)ˣ} (h : W ≤ U) :
    (ncls ((Aff W).subgroupOf (Aff U)) (shift U)).ncard = Nat.card W := by
  let f : W → Aff U := fun a => ⟨aff 1 (a : (ZMod p)ˣ), 1, U.one_mem, _, rfl⟩
  have hf : Function.Injective f := fun a c e =>
    Subtype.ext (Units.ext (aff_inj (congrArg Subtype.val e)).2)
  have e : ncls ((Aff W).subgroupOf (Aff U)) (shift U) = Set.range f := by
    ext σ
    constructor
    · rintro ⟨g, hg, rfl⟩
      obtain ⟨a, ha, b, hab⟩ := Subgroup.mem_subgroupOf.1 hg
      refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
      change _ = (g : Perm (ZMod p)) * aff 1 1 * (g : Perm (ZMod p))⁻¹
      rw [hab, aff_conj]
    · rintro ⟨a, rfl⟩
      refine ⟨⟨aff a 0, a, h a.2, 0, rfl⟩, Subgroup.mem_subgroupOf.2 ⟨a, a.2, 0, rfl⟩,
        Subtype.ext (aff_conj (a : (ZMod p)ˣ) 0).symm⟩
  rw [e, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ]

theorem cls_shift (U : Subgroup (ZMod p)ˣ) : (cls (shift U)).ncard = Nat.card U := by
  rw [← ncls_shift (le_refl U), Subgroup.subgroupOf_self]
  congr 1
  ext y
  simp [cls, ncls]

theorem Aff_normal (U W : Subgroup (ZMod p)ˣ) : ((Aff W).subgroupOf (Aff U)).Normal := by
  refine ⟨?_⟩
  rintro ⟨_, a, ha, b, rfl⟩ hn ⟨_, c, hc, d, rfl⟩
  obtain ⟨a', ha', b', h⟩ := Subgroup.mem_subgroupOf.1 hn
  obtain ⟨rfl, rfl⟩ := aff_inj h
  refine Subgroup.mem_subgroupOf.2 ⟨a, ha', c * b + d - a * d, ?_⟩
  change aff c d * aff a b * (aff c d)⁻¹ = _
  rw [mul_inv_eq_iff_eq_mul]
  ext z
  simp only [mul_apply, aff_apply]
  ring

end Affine

/-- The residue `2` modulo `41`; its powers form a group of order `20`. -/
def two41 : (ZMod 41)ˣ := ZMod.unitOfCoprime 2 (by decide)

theorem order_two41 : orderOf two41 = 20 := by
  rw [← orderOf_units, orderOf_eq_iff (by decide)]
  change (2 : ZMod 41) ^ 20 = 1 ∧ ∀ m < 20, 0 < m → (2 : ZMod 41) ^ m ≠ 1
  decide

/-- Drill `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup/index-five`. Let `N` be normal
of index `5` in a finite group and let `x` in `N` have `20` conjugates in `G`. Then there are one or five
pieces, and `x` has `20` or `4` conjugates in `N`; so not `10`, `5` or `2`. Both numbers occur, `4` in the
group of the maps `z ↦ az + b` modulo `41` with `a^20 = 1`. No subgroup lies strictly between `N` and
`G`, and the number of pieces is the index of a subgroup that contains `N`. -/
theorem index_five :
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal] (x : G), N.index = 5 → x ∈ N →
      (cls x).ncard = 20 →
        ((ncls N x).ncard ≠ 10 ∧ (ncls N x).ncard ≠ 5 ∧ (ncls N x).ncard ≠ 2) ∧
        (((pieces N x).ncard = 1 ∧ (ncls N x).ncard = 20) ∨
          ((pieces N x).ncard = 5 ∧ (ncls N x).ncard = 4)) ∧
        (∀ K : Subgroup G, N ≤ K → K = N ∨ K = ⊤) ∧
        ∃ K : Subgroup G, N ≤ K ∧ (pieces N x).ncard = K.index) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (N : Subgroup G) (x : G), N.Normal ∧ N.index = 5 ∧
      x ∈ N ∧ (cls x).ncard = 20 ∧ (ncls N x).ncard = 20) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G) (N : Subgroup G) (x : G), N.Normal ∧ N.index = 5 ∧
      x ∈ N ∧ (cls x).ncard = 20 ∧ (ncls N x).ncard = 4) := by
  have cU : Nat.card (Subgroup.zpowers two41) = 20 := by rw [Nat.card_zpowers, order_two41]
  have cW : Nat.card (Subgroup.zpowers (two41 ^ 5)) = 4 := by
    rw [Nat.card_zpowers, orderOf_pow, order_two41]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ N _ x hN _ hx
    have m := pieces_mul N x
    have o := one_or_prime Nat.prime_five hN x
    have k : ((pieces N x).ncard = 1 ∧ (ncls N x).ncard = 20) ∨
        ((pieces N x).ncard = 5 ∧ (ncls N x).ncard = 4) := by
      rw [hx] at m
      by_cases h : ∃ g, g ∉ N ∧ g * x = x * g
      · have := o.1 h
        rw [this] at m
        omega
      · have := o.2 h
        rw [this] at m
        omega
    exact ⟨by omega, k, nothing_between Nat.prime_five hN, _, le_sup_left, pieces_index N x⟩
  · let U := Subgroup.zpowers two41
    let i : Aff U → Aff U × Multiplicative (ZMod 5) := fun g => (g, 1)
    have hi : Function.Injective i := fun a b e => congrArg Prod.fst e
    refine ⟨Aff U × Multiplicative (ZMod 5), inferInstance, inferInstance,
      Subgroup.prod ⊤ ⊥, (shift U, 1), inferInstance, ?_, ⟨Subgroup.mem_top _, rfl⟩, ?_, ?_⟩
    · rw [Subgroup.index_prod, Subgroup.index_top, Subgroup.index_bot, one_mul,
        Nat.card_eq_fintype_card]
      rfl
    · have e : cls ((shift U, 1) : Aff U × Multiplicative (ZMod 5)) = i '' cls (shift U) := by
        ext ⟨y, s⟩
        constructor
        · rintro ⟨⟨g, k⟩, h⟩
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          exact ⟨y, ⟨g, h1⟩, Prod.ext rfl (by rw [h2]; simp [i])⟩
        · rintro ⟨_, ⟨g, rfl⟩, h⟩
          exact ⟨(g, 1), by rw [← h]; simp [i]⟩
      rw [e, Set.ncard_image_of_injective _ hi, cls_shift, cU]
    · have e : ncls (Subgroup.prod ⊤ ⊥) ((shift U, 1) : Aff U × Multiplicative (ZMod 5)) =
          i '' cls (shift U) := by
        ext ⟨y, s⟩
        constructor
        · rintro ⟨⟨g, k⟩, -, h⟩
          obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
          exact ⟨y, ⟨g, h1⟩, Prod.ext rfl (by rw [h2]; simp [i])⟩
        · rintro ⟨_, ⟨g, rfl⟩, h⟩
          exact ⟨(g, 1), ⟨Subgroup.mem_top _, rfl⟩, by rw [← h]; simp [i]⟩
      rw [e, Set.ncard_image_of_injective _ hi, cls_shift, cU]
  · let U := Subgroup.zpowers two41
    let W := Subgroup.zpowers (two41 ^ 5)
    have hW : W ≤ U := Subgroup.zpowers_le.2 (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) 5)
    have hA : Aff W ≤ Aff U := by
      rintro _ ⟨a, ha, b, rfl⟩
      exact ⟨a, hW ha, b, rfl⟩
    refine ⟨Aff U, inferInstance, inferInstance, (Aff W).subgroupOf (Aff U), shift U,
      Aff_normal U W, ?_, Subgroup.mem_subgroupOf.2 ⟨1, W.one_mem, 1, rfl⟩, ?_, ?_⟩
    · have h := ((Aff W).subgroupOf (Aff U)).card_mul_index
      rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hA).toEquiv, card_Aff, card_Aff, cU, cW] at h
      omega
    · rw [cls_shift, cU]
    · rw [ncls_shift hW, cW]

/-! ### Conjugate to a power -/

/-- The residue `2` modulo `7`; its powers are `1`, `2`, `4`. -/
def two7 : (ZMod 7)ˣ := ZMod.unitOfCoprime 2 (by decide)

/-- Drill `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup/conjugate-to-the-square`. There
is a group of odd order with an element `x ≠ e` that is conjugate to `x²`. The maps `z ↦ az + b` modulo
`7` with `a` in `{1, 2, 4}` and `b` arbitrary form a group with `21` elements. For `x : z ↦ z + 1` and
`g : z ↦ 2z` both `gx` and `x²g` are `z ↦ 2z + 2`, so `gxg⁻¹ = x²`; `g²` turns `x` into `x⁴` and does not
commute with it. In any group, if `g` turns `x` into `x⁻¹`, then `g²` commutes with `x`, and if the order of
`g` is odd, `g` too. So in a finite group of odd order no `x ≠ e` is conjugate to `x⁻¹`. -/
theorem conjugate_to_the_square :
    (∃ (G : Type) (_ : Group G) (_ : Finite G), Odd (Nat.card G) ∧ ∃ x : G, x ≠ 1 ∧ x ^ 2 ∈ cls x) ∧
    (∃ G : Subgroup (Perm (ZMod 7)),
      (∀ σ, σ ∈ G ↔ ∃ a ∈ ({1, 2, 4} : Finset (ZMod 7)), ∃ b, ∀ z, σ z = a * z + b) ∧
      Nat.card G = 21 ∧ ∃ x ∈ G, ∃ g ∈ G, (∀ z, x z = z + 1) ∧ (∀ z, g z = 2 * z) ∧ x ≠ 1 ∧
        (∀ z, (g * x) z = 2 * z + 2) ∧ (∀ z, (x ^ 2 * g) z = 2 * z + 2) ∧ g * x * g⁻¹ = x ^ 2 ∧
        g ^ 2 * x * (g ^ 2)⁻¹ = x ^ 4 ∧ ¬ Commute (g ^ 2) x) ∧
    (∀ (G : Type*) [Group G] (g x : G), g * x * g⁻¹ = x⁻¹ →
      Commute (g ^ 2) x ∧ (Odd (orderOf g) → Commute g x)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Odd (Nat.card G) → ∀ x : G, x ≠ 1 → x⁻¹ ∉ cls x) := by
  let G := Aff (Subgroup.zpowers two7)
  let x : Perm (ZMod 7) := aff 1 1
  let g : Perm (ZMod 7) := aff two7 0
  have hx : x ∈ G := ⟨1, Subgroup.one_mem _, 1, rfl⟩
  have hg : g ∈ G := ⟨two7, Subgroup.mem_zpowers _, 0, rfl⟩
  have x1 : x ≠ 1 := by decide
  have sq : g * x * g⁻¹ = x ^ 2 := mul_inv_eq_iff_eq_mul.2 (by decide)
  have o : orderOf two7 = 3 := by
    rw [← orderOf_units, orderOf_eq_iff (by decide)]
    change (2 : ZMod 7) ^ 3 = 1 ∧ ∀ m < 3, 0 < m → (2 : ZMod 7) ^ m ≠ 1
    decide
  have cG : Nat.card G = 21 := by rw [card_Aff, Nat.card_zpowers, o]
  have t3 : two7 ^ 3 = 1 := by rw [← o, pow_orderOf_eq_one]
  refine ⟨⟨G, inferInstance, inferInstance, by rw [cG]; decide, ⟨x, hx⟩, ?_, ⟨g, hg⟩, ?_⟩,
    ⟨G, ?_, cG, x, hx, g, hg, by decide, by decide, x1, by decide, by decide, sq,
      mul_inv_eq_iff_eq_mul.2 (by decide),
      ?_⟩, fun G _ g x => turn, ?_⟩
  · exact fun e => x1 (congrArg Subtype.val e)
  · exact Subtype.ext sq.symm
  · intro σ
    constructor
    · rintro ⟨a, ha, b, rfl⟩
      rw [mem_zpowers_iff 3 t3] at ha
      obtain ⟨k, rfl⟩ := ha
      refine ⟨_, ?_, b, fun z => rfl⟩
      revert k
      decide
    · rintro ⟨a, ha, b, h⟩
      have : ∃ k : Fin 3, a = ((two7 ^ (k : ℕ) : (ZMod 7)ˣ) : ZMod 7) := by
        clear h
        revert a
        decide
      obtain ⟨k, rfl⟩ := this
      exact ⟨_, Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _, b, Equiv.ext h⟩
  · change ¬ (g ^ 2 * x = x * g ^ 2)
    decide
  · rintro G _ _ hG x hx ⟨g, hg⟩
    have c := (turn hg.symm).2 (Odd.of_dvd_nat hG (orderOf_dvd_natCard g))
    have e : x⁻¹ = x := by rw [hg, c.eq, mul_inv_cancel_right]
    have o2 : orderOf x ∣ 2 := orderOf_dvd_of_pow_eq_one (by
      rw [pow_two]
      exact mul_eq_one_iff_eq_inv.2 e.symm)
    rcases (Nat.dvd_prime Nat.prime_two).1 o2 with h | h
    · exact hx (orderOf_eq_one_iff.1 h)
    · have := h ▸ Odd.of_dvd_nat hG (orderOf_dvd_natCard x)
      revert this
      decide

/-! ### Is there room? -/

/-- If `p` is the smallest prime that divides `|G|`, a normal subgroup with `p` elements lies in the
centre, and every class in it has one element. -/
theorem no_room {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (p : ℕ)
    (hp : (Nat.card G).minFac = p) (hN : Nat.card N = p) :
    ∀ n ∈ N, cls n = {n} ∧ ∀ g : G, n * g = g * n := by
  intro n hn
  have one : (cls n).ncard = 1 := by
    by_cases h1 : n = 1
    · rw [h1, Set.ncard_eq_one]
      exact ⟨1, by ext y; simp [cls]⟩
    · have sub : cls n ⊆ (N : Set G) \ {1} := by
        rintro _ ⟨g, rfl⟩
        refine ⟨‹N.Normal›.conj_mem n hn g, fun h => h1 ?_⟩
        exact conj_eq_one_iff.1 h
      have le := Set.ncard_le_ncard sub (Set.toFinite _)
      have c : (N : Set G).ncard = p := hN
      rw [Set.ncard_sdiff_singleton_of_mem N.one_mem, c] at le
      have pos : 0 < p := hN ▸ Nat.card_pos
      by_contra h
      have h0 : 2 ≤ (cls n).ncard := by
        have : 0 < (cls n).ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨n, 1, by simp⟩
        omega
      have := Nat.minFac_le_of_dvd h0 (class_dvd n)
      omega
  obtain ⟨m, hm⟩ := Set.ncard_eq_one.1 one
  have h : n ∈ cls n := ⟨1, by simp⟩
  rw [hm] at h
  obtain rfl : n = m := h
  refine ⟨hm, fun g => ?_⟩
  have h : g * n * g⁻¹ ∈ cls n := ⟨g, rfl⟩
  rw [hm] at h
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

/-- Drill `dev.grp.actions.orbit-counting.classes-in-a-normal-subgroup/must-be-central`.
Options 0 and 2: with `|G| = 12`, `|N| = 2` and with `|G| = 45`, `|N| = 3` all elements of `N` commute
with all of `G`. In general this holds if `|N|` is the smallest prime that divides `|G|`; then every
class in `N` has one element.
Options 1 and 3: the symmetries of a regular hexagon (`12`) and of a regular polygon with ten corners
(`20`) have a normal subgroup with `3` or `5` elements that does not lie in the centre. It consists of
turns, every reflection turns each turn into its inverse, and an element of `N` other than `e` is not its
own inverse. -/
theorem must_be_central :
    ((∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], Nat.card G = 12 → Nat.card N = 2 →
        ∀ n ∈ N, ∀ g : G, n * g = g * n) ∧
      (∃ N : Subgroup (DihedralGroup 6), N.Normal ∧ Nat.card (DihedralGroup 6) = 12 ∧
        Nat.card N = 3 ∧ (∃ n ∈ N, ∃ g, n * g ≠ g * n) ∧ (∀ n ∈ N, ∃ j, n = .r j) ∧
        ∀ n ∈ N, n ≠ 1 → n⁻¹ ≠ n) ∧
      (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal], Nat.card G = 45 → Nat.card N = 3 →
        ∀ n ∈ N, ∀ g : G, n * g = g * n) ∧
      (∃ N : Subgroup (DihedralGroup 10), N.Normal ∧ Nat.card (DihedralGroup 10) = 20 ∧
        Nat.card N = 5 ∧ (∃ n ∈ N, ∃ g, n * g ≠ g * n) ∧ (∀ n ∈ N, ∃ j, n = .r j) ∧
        ∀ n ∈ N, n ≠ 1 → n⁻¹ ≠ n)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal],
      Nat.card N = (Nat.card G).minFac → ∀ n ∈ N, cls n = {n} ∧ ∀ g : G, n * g = g * n) ∧
    (∀ (m : ℕ) (i j : ZMod m), DihedralGroup.sr i * .r j * (.sr i)⁻¹ = (.r j)⁻¹) := by
  have e6 := mem_zpowers_iff (a := (.r 2 : DihedralGroup 6)) 3 (by decide)
  have e10 := mem_zpowers_iff (a := (.r 2 : DihedralGroup 10)) 5 (by decide)
  refine ⟨⟨?_, ⟨Subgroup.zpowers (.r 2), ⟨?_⟩, DihedralGroup.nat_card, ?_, ?_, ?_, ?_⟩, ?_,
    ⟨Subgroup.zpowers (.r 2), ⟨?_⟩, DihedralGroup.nat_card, ?_, ?_, ?_, ?_⟩⟩, ?_, ?_⟩
  · intro G _ N _ hG hN n hn
    have := Nat.finite_of_card_ne_zero (α := G) (by omega)
    exact (no_room N 2 (by rw [hG]; norm_num) hN n hn).2
  · simp only [e6]
    decide +kernel
  · exact count (α := DihedralGroup 6) _ _ 3 e6 (by decide +kernel)
  · exact ⟨.r 2, Subgroup.mem_zpowers _, .sr 0, by decide⟩
  · simp only [e6]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, DihedralGroup.r_pow _ _⟩
  · simp only [e6]
    decide +kernel
  · intro G _ N _ hG hN n hn
    have := Nat.finite_of_card_ne_zero (α := G) (by omega)
    exact (no_room N 3 (by rw [hG]; norm_num) hN n hn).2
  · simp only [e10]
    decide +kernel
  · exact count (α := DihedralGroup 10) _ _ 5 e10 (by decide +kernel)
  · exact ⟨.r 2, Subgroup.mem_zpowers _, .sr 0, by decide⟩
  · simp only [e10]
    rintro _ ⟨k, rfl⟩
    exact ⟨_, DihedralGroup.r_pow _ _⟩
  · simp only [e10]
    decide +kernel
  · intro G _ _ N _ h
    exact no_room N _ rfl h
  · intro m i j
    rw [mul_inv_eq_iff_eq_mul, DihedralGroup.sr_mul_r, DihedralGroup.inv_r, DihedralGroup.r_mul_sr,
      sub_neg_eq_add]

end Arche.Drills.Items.ClassesInNormal
