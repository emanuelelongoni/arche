import Mathlib

/-! Certificates for the claims of the page `grp.cosets.product-is-subgroup`. Points `1, 2, 3, 4` are
`0, 1, 2, 3`, and permutations are composed from right to left. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.ProductSubgroup

/-! ### Shared -/

/-- `(HK)⁻¹ = KH`. -/
theorem inv_product {G : Type*} [Group G] (H K : Subgroup G) :
    ((H : Set G) * (K : Set G))⁻¹ = (K : Set G) * (H : Set G) := by
  simp [mul_inv_rev]

/-- Inverting both sides of `KH ⊆ HK` gives `HK ⊆ KH`. -/
theorem flip {G : Type*} [Group G] {H K : Subgroup G}
    (h : (K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G)) :
    (H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G) := by
  have := Set.inv_subset_inv.mpr h
  rwa [inv_product, inv_product] at this

/-- `HK` is a subgroup exactly when `KH ⊆ HK`. -/
theorem criterion {G : Type*} [Group G] (H K : Subgroup G) :
    (∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
      (K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G) := by
  constructor
  · rintro ⟨L, hL⟩ _ ⟨k, hk, h, hh, rfl⟩
    rw [← hL]
    refine L.mul_mem ?_ ?_
    · rw [← SetLike.mem_coe, hL]; exact ⟨1, H.one_mem, k, hk, one_mul k⟩
    · rw [← SetLike.mem_coe, hL]; exact ⟨h, hh, 1, K.one_mem, mul_one h⟩
  · intro inc
    refine ⟨{ carrier := (H : Set G) * (K : Set G), mul_mem' := ?_, one_mem' := ?_,
              inv_mem' := ?_ }, rfl⟩
    · rintro _ _ ⟨h, hh, k, hk, rfl⟩ ⟨h', hh', k', hk', rfl⟩
      obtain ⟨h'', hh'', k'', hk'', e⟩ := inc (Set.mul_mem_mul hk hh')
      refine ⟨h * h'', H.mul_mem hh hh'', k'' * k', K.mul_mem hk'' hk', ?_⟩
      simp only at e ⊢
      calc h * h'' * (k'' * k') = h * (h'' * k'') * k' := by group
        _ = h * k * (h' * k') := by rw [e]; group
    · exact ⟨1, H.one_mem, 1, K.one_mem, one_mul 1⟩
    · rintro _ ⟨h, hh, k, hk, rfl⟩
      simp only [mul_inv_rev]
      exact inc (Set.mul_mem_mul (K.inv_mem hk) (H.inv_mem hh))

/-- The subgroup `{e, s}` for an element with `s * s = e`. -/
def pair {G : Type*} [Group G] (s : G) (hs : s * s = 1) : Subgroup G where
  carrier := {1, s}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [hs]
  inv_mem' := by
    rintro x (rfl | rfl)
    · simp
    · exact Or.inr (inv_eq_of_mul_eq_one_left hs)

/-! ### The claims -/

/-- `grp.cosets.product-is-subgroup#in-s3`. -/
theorem in_s3 (H K : Subgroup (Equiv.Perm (Fin 3)))
    (hH : (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1})
    (hK : (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 2}) :
    (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, c[0, 2, 1]} ∧
    (c[0, 1, 2] : Equiv.Perm (Fin 3)) = c[0, 2, 1]⁻¹ ∧
    (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∉
      (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) := by
  have e : (H : Set (Equiv.Perm (Fin 3))) * (K : Set (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 0 2, c[0, 2, 1]} := by
    rw [hH, hK]
    ext x
    simp only [Set.mem_mul, Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp,
      exists_eq_left]
    revert x; decide
  refine ⟨e, by decide, ?_⟩
  rw [e]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- The subgroups of `in_s3` exist. -/
theorem in_s3_exists : ∃ H K : Subgroup (Equiv.Perm (Fin 3)),
    (H : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1} ∧
    (K : Set (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 2} :=
  ⟨pair (Equiv.swap 0 1) (by decide), pair (Equiv.swap 0 2) (by decide), rfl, rfl⟩

/-- `grp.cosets.product-is-subgroup#one-inclusion`. -/
theorem one_inclusion {G : Type*} [Group G] (H K : Subgroup G) :
    ((∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
      (K : Set G) * (H : Set G) ⊆ (H : Set G) * (K : Set G)) ∧
    ((∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G)) ↔
      (H : Set G) * (K : Set G) ⊆ (K : Set G) * (H : Set G)) :=
  ⟨criterion H K, (criterion H K).trans ⟨flip, flip⟩⟩

/-- `grp.cosets.product-is-subgroup#smallest`. -/
theorem smallest {G : Type*} [Group G] (H K L : Subgroup G) (hH : H ≤ L) (hK : K ≤ L) :
    (H : Set G) * (K : Set G) ⊆ (L : Set G) := by
  rintro _ ⟨h, hh, k, hk, rfl⟩
  exact L.mul_mem (hH hh) (hK hk)

/-- `grp.cosets.product-is-subgroup#conjugates`. -/
theorem conjugates {G : Type*} [Group G] (H : Subgroup G) (g : G)
    (all : (H : Set G) * ((fun x => g * x * g⁻¹) '' (H : Set G)) = Set.univ) : H = ⊤ := by
  obtain ⟨h, hh, _, ⟨h', hh', rfl⟩, e⟩ := all.symm ▸ Set.mem_univ g⁻¹
  have hg : g ∈ H := by
    have e' : h * g * h' = 1 := by
      have : h * g * h' = (h * (g * h' * g⁻¹)) * g := by group
      rw [this]; simp only at e; rw [e, inv_mul_cancel]
    have : g = h⁻¹ * h'⁻¹ := by
      rw [eq_inv_mul_iff_mul_eq, eq_inv_iff_mul_eq_one, e']
    rw [this]; exact H.mul_mem (H.inv_mem hh) (H.inv_mem hh')
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩ := all.symm ▸ Set.mem_univ x
  exact H.mul_mem ha (H.mul_mem (H.mul_mem hg hb) (H.inv_mem hg))

/-- `grp.cosets.product-is-subgroup#relations`. -/
theorem relations :
    (∀ (X : Type*) (R S : X → X → Prop), Equivalence R → Equivalence S →
      (Equivalence (fun x z => ∃ y, R x y ∧ S y z) ↔
        ∀ x z, (∃ y, R x y ∧ S y z) ↔ ∃ y, S x y ∧ R y z)) ∧
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      Equivalence (fun x y : G => x⁻¹ * y ∈ H) ∧ Equivalence (fun x y : G => x⁻¹ * y ∈ K) ∧
      ∀ x z : G, (∃ y, x⁻¹ * y ∈ H ∧ y⁻¹ * z ∈ K) ↔ x⁻¹ * z ∈ (H : Set G) * (K : Set G)) := by
  refine ⟨fun X R S hR hS => ⟨fun E x z => ⟨fun h => ?_, ?_⟩, fun c => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨y, h1, h2⟩ := E.symm h
    exact ⟨y, hS.symm h2, hR.symm h1⟩
  · rintro ⟨y, h1, h2⟩
    exact E.symm ⟨y, hR.symm h2, hS.symm h1⟩
  · exact fun x => ⟨x, hR.refl x, hS.refl x⟩
  · rintro x z ⟨y, h1, h2⟩
    exact (c z x).mpr ⟨y, hS.symm h2, hR.symm h1⟩
  · rintro x y z ⟨u, h1, h2⟩ ⟨v, h3, h4⟩
    obtain ⟨w, h5, h6⟩ := (c u v).mpr ⟨y, h2, h3⟩
    exact ⟨w, hR.trans h1 h5, hS.trans h6 h4⟩
  · intro G _ H K
    have eqv : ∀ L : Subgroup G, Equivalence (fun x y : G => x⁻¹ * y ∈ L) := fun L =>
      ⟨fun x => by simp, fun {x y} h => by simpa using L.inv_mem h,
        fun {x y z} h h' => by simpa [mul_assoc] using L.mul_mem h h'⟩
    refine ⟨eqv H, eqv K, fun x z => ⟨?_, ?_⟩⟩
    · rintro ⟨y, h1, h2⟩
      exact ⟨_, h1, _, h2, by simp [mul_assoc]⟩
    · rintro ⟨h, hh, k, hk, e⟩
      refine ⟨x * h, by simpa using hh, ?_⟩
      simp only at e
      have : (x * h)⁻¹ * z = k := by
        rw [mul_inv_rev, mul_assoc, ← e, inv_mul_cancel_left]
      rw [this]; exact hk

/-- The stabiliser of `4` in `S₄`. -/
abbrev fix4 : Subgroup (Equiv.Perm (Fin 4)) := MulAction.stabilizer _ (3 : Fin 4)

/-- The powers of `(1 2 3 4)`. -/
abbrev C4 : Subgroup (Equiv.Perm (Fin 4)) := Subgroup.zpowers c[0, 1, 2, 3]

theorem mem_fix4 (g : Equiv.Perm (Fin 4)) : g ∈ fix4 ↔ g 3 = 3 := Iff.rfl

theorem fix4_mul_C4 : (fix4 : Set (Equiv.Perm (Fin 4))) * (C4 : Set (Equiv.Perm (Fin 4))) =
    Set.univ := by
  refine Set.eq_univ_of_forall fun g => ?_
  have : ∀ g : Equiv.Perm (Fin 4), ∃ i : Fin 4,
      (g * ((c[0, 1, 2, 3] : Equiv.Perm (Fin 4)) ^ (i : ℕ))⁻¹) 3 = 3 := by decide +kernel
  obtain ⟨i, hi⟩ := this g
  exact ⟨_, (mem_fix4 _).mpr hi, _, Subgroup.npow_mem_zpowers _ (i : ℕ), by simp⟩

/-- Conjugating by `(1 2)`, which leaves `4` alone, moves `(1 2 3 4)` out of its powers. -/
theorem conj_C4 : Equiv.swap 0 1 * c[0, 1, 2, 3] * (Equiv.swap 0 1)⁻¹ ∉ C4 := by
  intro h
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h
  have c : Commute (c[0, 1, 2, 3] : Equiv.Perm (Fin 4))
      (Equiv.swap 0 1 * c[0, 1, 2, 3] * (Equiv.swap 0 1)⁻¹) := by
    rw [← hn]; exact (Commute.refl _).zpow_right n
  revert c
  unfold Commute SemiconjBy
  decide +kernel

/-- Conjugating by `(1 2 3 4)` moves `(2 3)` out of the stabiliser of `4`. -/
theorem conj_fix4 : Equiv.swap 1 2 ∈ fix4 ∧
    c[0, 1, 2, 3] * Equiv.swap 1 2 * (c[0, 1, 2, 3])⁻¹ ∉ fix4 := by
  rw [mem_fix4, mem_fix4]; decide +kernel

/-- `grp.cosets.product-is-subgroup#respects`. -/
theorem respects :
    (∀ (G : Type*) [Group G] (H K : Subgroup G),
      (∀ h ∈ H, ({h} : Set G) * (K : Set G) = (K : Set G) * {h}) →
      (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) ∧
    (fix4 : Set (Equiv.Perm (Fin 4))) * (C4 : Set (Equiv.Perm (Fin 4))) = Set.univ ∧
    (fix4 : Set (Equiv.Perm (Fin 4))) * (C4 : Set (Equiv.Perm (Fin 4))) =
      (C4 : Set (Equiv.Perm (Fin 4))) * (fix4 : Set (Equiv.Perm (Fin 4))) ∧
    (¬ ∀ h ∈ fix4, ({h} : Set (Equiv.Perm (Fin 4))) * (C4 : Set (Equiv.Perm (Fin 4))) =
      (C4 : Set (Equiv.Perm (Fin 4))) * {h}) ∧
    (¬ ∀ k ∈ C4, ({k} : Set (Equiv.Perm (Fin 4))) * (fix4 : Set (Equiv.Perm (Fin 4))) =
      (fix4 : Set (Equiv.Perm (Fin 4))) * {k}) := by
  -- from `xL = Lx` follows `xlx⁻¹ ∈ L`
  have conj : ∀ (x l : Equiv.Perm (Fin 4)) (L : Subgroup (Equiv.Perm (Fin 4))), l ∈ L →
      ({x} : Set (Equiv.Perm (Fin 4))) * (L : Set (Equiv.Perm (Fin 4))) =
        (L : Set (Equiv.Perm (Fin 4))) * {x} → x * l * x⁻¹ ∈ L := by
    intro x l L hl e
    have : x * l ∈ (L : Set (Equiv.Perm (Fin 4))) * {x} := e ▸ ⟨x, rfl, l, hl, rfl⟩
    obtain ⟨l', hl', _, rfl, e'⟩ := this
    simp only at e'
    rw [← e', mul_inv_cancel_right]; exact hl'
  refine ⟨fun G _ H K h => ?_, fix4_mul_C4, ?_, fun h => ?_, fun h => ?_⟩
  · ext x
    constructor
    · rintro ⟨a, ha, k, hk, rfl⟩
      obtain ⟨k', hk', _, rfl, e⟩ := (h a ha) ▸ Set.mul_mem_mul (Set.mem_singleton a) hk
      exact ⟨k', hk', _, ha, e⟩
    · rintro ⟨k, hk, a, ha, rfl⟩
      obtain ⟨_, rfl, k', hk', e⟩ := (h a ha).symm ▸ Set.mul_mem_mul hk (Set.mem_singleton a)
      exact ⟨_, ha, k', hk', e⟩
  · rw [← inv_product fix4 C4, fix4_mul_C4, Set.inv_univ]
  · exact conj_C4 (conj _ _ C4 (Subgroup.mem_zpowers _)
      (h (Equiv.swap 0 1) (by rw [mem_fix4]; decide)))
  · exact conj_fix4.2 (conj _ _ fix4 conj_fix4.1 (h _ (Subgroup.mem_zpowers _)))

/-- `grp.cosets.product-is-subgroup#subspaces`. Also `U + W = W + U` holds without a condition. -/
theorem subspaces {F V : Type*} [Field F] [AddCommGroup V] [Module F V] (U W : Submodule F V) :
    (∃ S : Submodule F V, (S : Set V) = {v | ∃ u ∈ U, ∃ w ∈ W, u + w = v}) ∧
    (U : Set V) + (W : Set V) = (W : Set V) + (U : Set V) := by
  refine ⟨⟨U ⊔ W, ?_⟩, add_comm _ _⟩
  ext v
  exact Submodule.mem_sup

end Arche.Drills.Claims.ProductSubgroup
