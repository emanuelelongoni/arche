import Mathlib

/-!
Certificates for worked solutions of exercises on small non-abelian semidirect products:
the affine groups of `ZMod p`, the Heisenberg group, `F₂₀`, `Dic₅` and `C₇ ⋊ C₃`.
-/

namespace Arche.Lessons.Sol.L8.B30

open Equiv SemidirectProduct

/-! ### Affine maps of `ZMod p` -/

section Affine

variable {p : ℕ}

/-- The map `x ↦ u x + k`. -/
def aff (u : (ZMod p)ˣ) (k : ZMod p) : Perm (ZMod p) where
  toFun x := u * x + k
  invFun y := (u⁻¹ : (ZMod p)ˣ) * (y - k)
  left_inv x := by simp
  right_inv y := by simp

@[simp] lemma aff_apply (u : (ZMod p)ˣ) (k x : ZMod p) : aff u k x = u * x + k := rfl

lemma aff_mul (c c' : (ZMod p)ˣ) (k k' : ZMod p) :
    aff c k * aff c' k' = aff (c * c') (c * k' + k) := by
  ext x; simp [Perm.mul_apply]; ring

lemma aff_one : aff (1 : (ZMod p)ˣ) 0 = 1 := by ext x; simp

lemma aff_inv (c : (ZMod p)ˣ) (k : ZMod p) :
    (aff c k)⁻¹ = aff c⁻¹ (-((c⁻¹ : (ZMod p)ˣ) * k)) := by
  apply inv_eq_of_mul_eq_one_right
  rw [aff_mul, mul_inv_cancel, ← aff_one]
  congr 1
  rw [mul_neg, ← mul_assoc, Units.mul_inv]; ring

lemma aff_inj {c c' : (ZMod p)ˣ} {k k' : ZMod p} (h : aff c k = aff c' k') : c = c' ∧ k = k' := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp at h0 h1
  subst h0
  exact ⟨Units.ext (by simpa using h1), rfl⟩

/-- The group of the maps `x ↦ c x + k` with `c ∈ U`. -/
def GU (U : Subgroup (ZMod p)ˣ) : Subgroup (Perm (ZMod p)) where
  carrier := {σ | ∃ c ∈ U, ∃ k, σ = aff c k}
  one_mem' := ⟨1, one_mem _, 0, aff_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨c, hc, k, rfl⟩ ⟨c', hc', k', rfl⟩
    exact ⟨c * c', mul_mem hc hc', _, aff_mul _ _ _ _⟩
  inv_mem' := by
    rintro _ ⟨c, hc, k, rfl⟩
    exact ⟨c⁻¹, inv_mem hc, _, aff_inv _ _⟩

/-- The element `x ↦ c x + k` of `GU U`. -/
def el (U : Subgroup (ZMod p)ˣ) (c : U) (k : ZMod p) : GU U := ⟨aff c.1 k, c.1, c.2, k, rfl⟩

lemma el_bij (U : Subgroup (ZMod p)ˣ) :
    Function.Bijective (fun x : U × ZMod p => el U x.1 x.2) := by
  constructor
  · rintro ⟨c, k⟩ ⟨c', k'⟩ h
    obtain ⟨h1, h2⟩ := aff_inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext h1) h2
  · rintro ⟨σ, c, hc, k, rfl⟩
    exact ⟨(⟨c, hc⟩, k), rfl⟩

lemma card_GU (U : Subgroup (ZMod p)ˣ) : Nat.card (GU U) = Nat.card U * p := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (el_bij U)), Nat.card_prod, Nat.card_zmod]

/-- Translation by `1`. -/
def t (p : ℕ) : Perm (ZMod p) := aff 1 1

lemma t_pow (n : ℕ) : t p ^ n = aff 1 (n : ZMod p) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, aff_one]
  | succ n ih => rw [pow_succ, ih, t, aff_mul]; simp [add_comm]

lemma mem_zpowers_t [NeZero p] (σ : Perm (ZMod p)) :
    σ ∈ Subgroup.zpowers (t p) ↔ ∃ j : ZMod p, σ = aff 1 j := by
  constructor
  · rintro ⟨n, rfl⟩
    have : Subgroup.zpowers (t p) ≤ GU (⊥ : Subgroup (ZMod p)ˣ) :=
      Subgroup.zpowers_le.mpr ⟨1, one_mem _, 1, rfl⟩
    obtain ⟨c, hc, k, h⟩ := this (Subgroup.zpow_mem _ (Subgroup.mem_zpowers (t p)) n)
    rw [Subgroup.mem_bot] at hc
    subst hc
    exact ⟨k, h⟩
  · rintro ⟨j, rfl⟩
    have h := t_pow (p := p) j.val
    rw [ZMod.natCast_zmod_val] at h
    exact ⟨(j.val : ℤ), (zpow_natCast _ _).trans h⟩

lemma conj_t (σ : Perm (ZMod p)) (j : ZMod p) :
    σ * t p * σ⁻¹ = aff 1 j ↔ ∀ x, σ (x + 1) = σ x + j := by
  rw [mul_inv_eq_iff_eq_mul]
  constructor
  · intro h x
    simpa [t, Perm.mul_apply] using DFunLike.congr_fun h x
  · intro h
    ext x
    simpa [t, Perm.mul_apply] using h x

lemma conj_t_aff (c : (ZMod p)ˣ) (d : ZMod p) : aff c d * t p * (aff c d)⁻¹ = aff 1 (c : ZMod p) := by
  rw [conj_t]
  intro x
  simp; ring

/-- The normaliser of the translations consists exactly of the affine maps. -/
lemma normalizer_t [Fact p.Prime] (σ : Perm (ZMod p)) :
    σ ∈ Subgroup.normalizer (Subgroup.zpowers (t p) : Set (Perm (ZMod p)))
      ↔ σ ∈ GU (⊤ : Subgroup (ZMod p)ˣ) := by
  constructor
  · intro h
    have h1 : σ * t p * σ⁻¹ ∈ Subgroup.zpowers (t p) :=
      (Subgroup.mem_normalizer_iff.mp h (t p)).mp (Subgroup.mem_zpowers _)
    obtain ⟨j, hj⟩ := (mem_zpowers_t _).mp h1
    rw [conj_t] at hj
    have key : ∀ n : ℕ, σ (n : ZMod p) = σ 0 + j * n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, hj, ih]; ring
    have key' : ∀ x : ZMod p, σ x = j * x + σ 0 := by
      intro x
      have := key x.val
      rw [ZMod.natCast_zmod_val] at this
      rw [this, add_comm]
    have hj0 : j ≠ 0 := by
      intro h0
      have : σ 1 = σ 0 := by rw [key' 1, h0]; simp
      exact one_ne_zero (σ.injective this)
    refine ⟨Units.mk0 j hj0, Subgroup.mem_top _, σ 0, ?_⟩
    ext x
    simpa using key' x
  · rintro ⟨c, -, d, rfl⟩
    have hle : ∀ x ∈ Subgroup.zpowers (t p),
        aff c d * x * (aff c d)⁻¹ ∈ Subgroup.zpowers (t p) := by
      rintro _ ⟨n, rfl⟩
      rw [← conj_zpow, conj_t_aff]
      exact Subgroup.zpow_mem _ ((mem_zpowers_t _).mpr ⟨_, rfl⟩) n
    rw [Subgroup.mem_normalizer_iff]
    intro x
    refine ⟨hle x, fun hx => ?_⟩
    have himg : (fun x => aff c d * x * (aff c d)⁻¹) ''
        (Subgroup.zpowers (t p) : Set (Perm (ZMod p))) = Subgroup.zpowers (t p) := by
      apply Set.eq_of_subset_of_ncard_le
      · rintro _ ⟨y, hy, rfl⟩
        exact hle y hy
      · rw [Set.ncard_image_of_injective]
        intro a b hab
        simpa using hab
      · exact Set.toFinite _
    have hx' : aff c d * x * (aff c d)⁻¹ ∈ (Subgroup.zpowers (t p) : Set (Perm (ZMod p))) := hx
    rw [← himg] at hx'
    obtain ⟨y, hy, hxy⟩ := hx'
    have : y = x := by simpa using hxy
    exact this ▸ hy

lemma normalizer_t_eq [Fact p.Prime] :
    Subgroup.normalizer (Subgroup.zpowers (t p) : Set (Perm (ZMod p)))
      = GU (⊤ : Subgroup (ZMod p)ˣ) := by
  ext σ; exact normalizer_t σ

lemma card_top_GU [Fact p.Prime] : Nat.card (GU (⊤ : Subgroup (ZMod p)ˣ)) = (p - 1) * p := by
  rw [card_GU, Subgroup.card_top, Nat.card_eq_fintype_card, ZMod.card_units]

end Affine

/-! ### `C₇ ⋊ C₃` inside the permutations of `ZMod 7` -/

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

def two7 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
def U3 : Subgroup (ZMod 7)ˣ := (powMonoidHom 3).ker

/-- `C₇ ⋊ C₃` as the atom defines it: generated by `x ↦ x + 1` and `x ↦ 2x`. -/
def C73 : Subgroup (Perm (ZMod 7)) := Subgroup.closure {t 7, aff two7 0}

lemma mem_U3 (c : (ZMod 7)ˣ) : c ∈ U3 ↔ c = 1 ∨ c = two7 ∨ c = two7 ^ 2 := by
  rw [U3, MonoidHom.mem_ker, powMonoidHom_apply]
  revert c; decide

lemma C73_eq : C73 = GU U3 := by
  apply le_antisymm
  · rw [C73, Subgroup.closure_le]
    rintro σ (rfl | rfl)
    · exact ⟨1, one_mem _, 1, rfl⟩
    · exact ⟨two7, (mem_U3 _).mpr (Or.inr (Or.inl rfl)), 0, rfl⟩
  · rintro _ ⟨c, hc, k, rfl⟩
    have ht : t 7 ∈ C73 := Subgroup.subset_closure (by simp)
    have hm : aff two7 0 ∈ C73 := Subgroup.subset_closure (by simp)
    have h1 : aff 1 k ∈ C73 := by
      have := pow_mem ht k.val
      rwa [t_pow, ZMod.natCast_zmod_val] at this
    have h2 : aff c 0 ∈ C73 := by
      rcases (mem_U3 c).mp hc with rfl | rfl | rfl
      · rw [aff_one]; exact one_mem _
      · exact hm
      · have := pow_mem hm 2
        rw [pow_two, aff_mul] at this
        simpa [pow_two] using this
    have := mul_mem h1 h2
    rwa [aff_mul, one_mul, mul_zero, zero_add] at this

lemma card_U3 : Nat.card U3 = 3 := by
  have : Fintype U3 := Fintype.subtype ({1, two7, two7 ^ 2} : Finset (ZMod 7)ˣ) (fun c => by
    rw [mem_U3]; simp)
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype ({1, two7, two7 ^ 2} : Finset (ZMod 7)ˣ)
    (fun c => by rw [mem_U3]; simp)]
  decide

/-! ### Exercise 7 -/

/-- x.grp.zoo.small-nonabelian-semidirect-products.07.solution -/
theorem solution07 :
    -- (a) the class of `a` in `C₇ ⋊ C₃`, and no element of it inverts `a`
    (∀ b : Perm (ZMod 7), (∃ g ∈ C73, g * t 7 * g⁻¹ = b) ↔ b = t 7 ∨ b = t 7 ^ 2 ∨ b = t 7 ^ 4) ∧
    (¬ ∃ g ∈ C73, g * t 7 * g⁻¹ = (t 7)⁻¹) ∧
    -- (b) `(1 6)(2 5)(3 4)` is `x ↦ -x` and inverts `a`
    ((swap (1 : ZMod 7) 6 * swap 2 5 * swap 3 4 : Perm (ZMod 7)) = Equiv.neg (ZMod 7)) ∧
    (Equiv.neg (ZMod 7) * t 7 * (Equiv.neg (ZMod 7))⁻¹ = (t 7)⁻¹) ∧
    -- (c) the normaliser of `⟨a⟩`
    (∀ σ : Perm (ZMod 7), Subgroup.map (MulAut.conj σ).toMonoidHom (Subgroup.zpowers (t 7))
        = Subgroup.zpowers (t 7) ↔ ∃ k d : ZMod 7, k ≠ 0 ∧ ∀ x, σ x = k * x + d) ∧
    Nat.card {σ : Perm (ZMod 7) // Subgroup.map (MulAut.conj σ).toMonoidHom (Subgroup.zpowers (t 7))
        = Subgroup.zpowers (t 7)} = 42 ∧
    C73 ≤ Subgroup.normalizer (Subgroup.zpowers (t 7) : Set (Perm (ZMod 7))) ∧
    Nat.card C73 = 21 ∧
    C73.relIndex (Subgroup.normalizer (Subgroup.zpowers (t 7) : Set (Perm (ZMod 7)))) = 2 := by
  have hcl : ∀ b : Perm (ZMod 7),
      (∃ g ∈ C73, g * t 7 * g⁻¹ = b) ↔ b = t 7 ∨ b = t 7 ^ 2 ∨ b = t 7 ^ 4 := by
    intro b
    have e2 : t 7 ^ 2 = aff 1 ((two7 : (ZMod 7)ˣ) : ZMod 7) := by
      rw [t_pow]; congr 1
    have e4 : t 7 ^ 4 = aff 1 ((two7 ^ 2 : (ZMod 7)ˣ) : ZMod 7) := by
      rw [t_pow]; congr 1
    have e1 : t 7 = aff 1 ((1 : (ZMod 7)ˣ) : ZMod 7) := rfl
    rw [C73_eq]
    constructor
    · rintro ⟨g, ⟨c, hc, k, rfl⟩, rfl⟩
      rw [conj_t_aff]
      rcases (mem_U3 c).mp hc with rfl | rfl | rfl
      · exact Or.inl e1.symm
      · exact Or.inr (Or.inl e2.symm)
      · exact Or.inr (Or.inr e4.symm)
    · have key : ∀ c ∈ U3, ∃ g ∈ GU U3, g * t 7 * g⁻¹ = aff 1 (c : ZMod 7) := fun c hc =>
        ⟨aff c 0, ⟨c, hc, 0, rfl⟩, conj_t_aff _ _⟩
      rintro (h | h | h)
      · obtain ⟨g, hg, e⟩ := key 1 (one_mem _)
        exact ⟨g, hg, e.trans (e1.symm.trans h.symm)⟩
      · obtain ⟨g, hg, e⟩ := key two7 ((mem_U3 _).mpr (Or.inr (Or.inl rfl)))
        exact ⟨g, hg, e.trans (e2.symm.trans h.symm)⟩
      · obtain ⟨g, hg, e⟩ := key (two7 ^ 2) ((mem_U3 _).mpr (Or.inr (Or.inr rfl)))
        exact ⟨g, hg, e.trans (e4.symm.trans h.symm)⟩
  have hinv : (t 7)⁻¹ = aff 1 (-1) := by
    rw [t, aff_inv]; simp
  have hmapiff : ∀ σ : Perm (ZMod 7), Subgroup.map (MulAut.conj σ).toMonoidHom (Subgroup.zpowers (t 7))
      = Subgroup.zpowers (t 7)
      ↔ σ ∈ Subgroup.normalizer (Subgroup.zpowers (t 7) : Set (Perm (ZMod 7))) := by
    intro σ
    rw [Subgroup.mem_normalizer_iff]
    constructor
    · intro h x
      conv_rhs => rw [← h]
      rw [Subgroup.mem_map]
      constructor
      · intro hx; exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, hxy⟩
        have : y = x := (MulAut.conj σ).injective hxy
        exact this ▸ hy
    · intro h
      ext y
      rw [Subgroup.mem_map]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact (h x).mp hx
      · intro hy
        refine ⟨σ⁻¹ * y * σ, (h _).mpr ?_, ?_⟩
        · have : σ * (σ⁻¹ * y * σ) * σ⁻¹ = y := by group
          rwa [this]
        · change σ * (σ⁻¹ * y * σ) * σ⁻¹ = y
          group
  have hchar : ∀ σ : Perm (ZMod 7), σ ∈ GU (⊤ : Subgroup (ZMod 7)ˣ)
      ↔ ∃ k d : ZMod 7, k ≠ 0 ∧ ∀ x, σ x = k * x + d := by
    intro σ
    constructor
    · rintro ⟨c, -, d, rfl⟩
      exact ⟨c, d, c.ne_zero, fun x => rfl⟩
    · rintro ⟨k, d, hk, h⟩
      exact ⟨Units.mk0 k hk, Subgroup.mem_top _, d, Equiv.ext (fun x => by simpa using h x)⟩
  have hle : C73 ≤ Subgroup.normalizer (Subgroup.zpowers (t 7) : Set (Perm (ZMod 7))) := by
    rw [C73_eq, normalizer_t_eq]
    rintro _ ⟨c, -, k, rfl⟩
    exact ⟨c, Subgroup.mem_top _, k, rfl⟩
  have h21 : Nat.card C73 = 21 := by
    rw [C73_eq, card_GU, card_U3]
  have h42 : Nat.card (Subgroup.normalizer (Subgroup.zpowers (t 7) : Set (Perm (ZMod 7)))) = 42 := by
    rw [normalizer_t_eq, card_top_GU]
  refine ⟨hcl, ?_, ?_, ?_, fun σ => ?_, ?_, hle, h21, ?_⟩
  · rintro ⟨g, hg, h⟩
    rw [hinv] at h
    have key : ∀ c ∈ U3, (c : ZMod 7) ≠ -1 := by
      intro c hc
      rcases (mem_U3 c).mp hc with rfl | rfl | rfl <;> decide
    rw [C73_eq] at hg
    obtain ⟨c, hc, k, rfl⟩ := hg
    rw [conj_t_aff] at h
    exact key c hc (aff_inj h).2
  · decide
  · have : Equiv.neg (ZMod 7) = aff (-1) 0 := by
      ext x; simp
    rw [this, conj_t_aff, hinv]
    simp
  · rw [hmapiff, normalizer_t, hchar]
  · rw [Nat.card_congr (Equiv.subtypeEquivRight hmapiff)]
    exact h42
  · have := Subgroup.relIndex_mul_relIndex ⊥ C73 _ bot_le hle
    rw [Subgroup.relIndex_bot_left, Subgroup.relIndex_bot_left, h21, h42] at this
    omega

/-! ### Exercise 14 -/

/-- x.grp.zoo.small-nonabelian-semidirect-products.14.solution -/
theorem solution14 :
    (∀ σ : Perm (ZMod 5),
      σ ∈ Subgroup.normalizer (Subgroup.zpowers (t 5) : Set (Perm (ZMod 5)))
        ↔ ∃ c k : ZMod 5, c ≠ 0 ∧ ∀ x, σ x = c * x + k) ∧
    Nat.card (Subgroup.normalizer (Subgroup.zpowers (t 5) : Set (Perm (ZMod 5)))) = 20 ∧
    (∀ x : ZMod 5, t 5 x = x + 1) := by
  refine ⟨fun σ => ?_, ?_, fun x => by simp [t]⟩
  · rw [normalizer_t]
    constructor
    · rintro ⟨c, -, d, rfl⟩
      exact ⟨c, d, c.ne_zero, fun x => rfl⟩
    · rintro ⟨k, d, hk, h⟩
      exact ⟨Units.mk0 k hk, Subgroup.mem_top _, d, Equiv.ext (fun x => by simpa using h x)⟩
  · rw [normalizer_t_eq, card_top_GU]

/-! ### Semidirect products of cyclic groups -/

/-- The cyclic group of order `n`, written multiplicatively. -/
abbrev Cy (n : ℕ) := Multiplicative (ZMod n)

/-- The homomorphism `C_m → M` sending the generator to `x`. -/
def cyc {M : Type*} [Monoid M] (m : ℕ) [NeZero m] (x : M) (h : x ^ m = 1) : Cy m →* M where
  toFun k := x ^ k.toAdd.val
  map_one' := by simp
  map_mul' a b := by
    rw [← pow_add, toAdd_mul, ZMod.val_add]
    exact (pow_eq_pow_mod _ h).symm

lemma cyc_apply {M : Type*} [Monoid M] (m : ℕ) [NeZero m] (x : M) (h : x ^ m = 1) (k : Cy m) :
    cyc m x h k = x ^ k.toAdd.val := rfl

/-- Multiplication by a unit, as an automorphism of `C_n`. -/
def uAut (n : ℕ) : (ZMod n)ˣ →* MulAut (Cy n) where
  toFun u :=
    { toFun := fun x => Multiplicative.ofAdd (u * x.toAdd)
      invFun := fun x => Multiplicative.ofAdd ((u⁻¹ : (ZMod n)ˣ) * x.toAdd)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      map_mul' := fun x y => by simp [mul_add, ofAdd_add] }
  map_one' := by ext x; simp
  map_mul' u v := by ext x; simp [mul_assoc]

@[simp] lemma uAut_apply (n : ℕ) (u : (ZMod n)ˣ) (x : Cy n) :
    uAut n u x = Multiplicative.ofAdd (u * x.toAdd) := rfl

lemma uAut_bij (n : ℕ) [NeZero n] : Function.Bijective (uAut n) := by
  constructor
  · intro u v h
    have := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
    simp at this
    exact Units.ext this
  · intro f
    let g : ZMod n →+ ZMod n := MonoidHom.toAdditive f.toMonoidHom
    let g' : ZMod n →+ ZMod n := MonoidHom.toAdditive f.symm.toMonoidHom
    have lin : ∀ (h : ZMod n →+ ZMod n) (x : ZMod n), h x = h 1 * x := by
      intro h x
      have := map_zsmul h (x.val : ℤ) (1 : ZMod n)
      simpa [mul_comm] using this
    have h1 : g 1 * g' 1 = 1 := by
      rw [← lin g]
      change (f (f.symm (Multiplicative.ofAdd 1))).toAdd = 1
      simp
    refine ⟨Units.mkOfMulEqOne _ _ h1, ?_⟩
    ext x
    apply Multiplicative.toAdd.injective
    exact (lin g x.toAdd).symm

instance {N H : Type*} [Group N] [Group H] [DecidableEq N] [DecidableEq H] (φ : H →* MulAut N) :
    DecidableEq (N ⋊[φ] H) := equivProd.decidableEq

instance {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H] (φ : H →* MulAut N) :
    Fintype (N ⋊[φ] H) := Fintype.ofEquiv _ equivProd.symm

/-! ### Exercise 11 -/

def act2 : Cy 3 →* MulAut (Cy 7) := (uAut 7).comp (cyc 3 two7 (by decide))

lemma recognise (G : Type*) [Group G] (a b : G) (hgen : Subgroup.closure {a, b} = ⊤)
    (ha : orderOf a = 7) (hb : b ^ 3 = 1) (hb1 : b ≠ 1) (hrel : b * a * b⁻¹ = a ^ 4) :
    Nat.card G = 21 ∧ Nonempty (Cy 7 ⋊[act2] Cy 3 ≃* G) := by
  have ha7 : a ^ 7 = 1 := by rw [← ha]; exact pow_orderOf_eq_one a
  set b' := b ^ 2 with hb'
  have hb'3 : b' ^ 3 = 1 := by
    rw [hb', ← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul, hb, one_pow]
  have hb'b : b' ^ 2 = b := by
    rw [hb', ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hb, one_mul, pow_one]
  have hb'1 : b' ≠ 1 := by
    intro h; apply hb1; rw [← hb'b, h, one_pow]
  have conj4 : ∀ n : ℕ, b * a ^ n * b⁻¹ = a ^ (4 * n) := by
    intro n; rw [← conj_pow, hrel, ← pow_mul]
  have hrel' : b' * a * b'⁻¹ = a ^ 2 := by
    have : b' * a * b'⁻¹ = b * (b * a * b⁻¹) * b⁻¹ := by
      rw [hb', pow_two]; group
    rw [this, hrel, conj4, show 4 * 4 = 7 * 2 + 2 from rfl, pow_add, pow_mul, ha7, one_pow,
      one_mul]
  have conj2 : ∀ (j n : ℕ), b' ^ j * a ^ n * (b' ^ j)⁻¹ = a ^ (2 ^ j * n) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro n
      have : b' ^ (j + 1) * a ^ n * (b' ^ (j + 1))⁻¹ = b' ^ j * (b' * a ^ n * b'⁻¹) * (b' ^ j)⁻¹ := by
        rw [pow_succ]; group
      rw [this, ← conj_pow, hrel', ← pow_mul a, ih, pow_succ]
      congr 1; ring
  let f1 := cyc 7 a ha7
  let f2 := cyc 3 b' hb'3
  have comp : ∀ g : Cy 3, f1.comp (act2 g).toMonoidHom = (MulAut.conj (f2 g)).toMonoidHom.comp f1 := by
    intro g
    refine MonoidHom.ext fun n => ?_
    change a ^ (((two7 ^ g.toAdd.val : (ZMod 7)ˣ) : ZMod 7) * n.toAdd).val
      = b' ^ g.toAdd.val * a ^ n.toAdd.val * (b' ^ g.toAdd.val)⁻¹
    rw [conj2, ZMod.val_mul]
    have h2 : (((two7 ^ g.toAdd.val : (ZMod 7)ˣ) : ZMod 7)).val = 2 ^ g.toAdd.val % 7 := by
      rw [Units.val_pow_eq_pow_val, show (two7 : ZMod 7) = ((2 : ℕ) : ZMod 7) from rfl,
        ← Nat.cast_pow, ZMod.val_natCast]
    rw [h2, pow_eq_pow_mod _ ha7]
    conv_rhs => rw [pow_eq_pow_mod _ ha7]
    congr 1
    simp [Nat.mul_mod]
  let F : Cy 7 ⋊[act2] Cy 3 →* G := lift f1 f2 comp
  have hFa : F (inl (Multiplicative.ofAdd 1)) = a := by
    rw [lift_inl]
    change a ^ (1 : ZMod 7).val = a
    rw [show (1 : ZMod 7).val = 1 from rfl, pow_one]
  have hFb : F (inr (Multiplicative.ofAdd 1)) = b' := by
    rw [lift_inr]
    change b' ^ (1 : ZMod 3).val = b'
    rw [show (1 : ZMod 3).val = 1 from rfl, pow_one]
  have hsurj : Function.Surjective F := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (rfl | rfl)
    · exact ⟨_, hFa⟩
    · refine ⟨inr (Multiplicative.ofAdd 1) ^ 2, ?_⟩
      rw [map_pow, hFb, hb'b]
  have : Finite G := Finite.of_surjective F hsurj
  have h21 : Nat.card (Cy 7 ⋊[act2] Cy 3) = 21 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hle : Nat.card G ≤ 21 := h21 ▸ Nat.card_le_card_of_surjective F hsurj
  have h7 : 7 ∣ Nat.card G := ha ▸ orderOf_dvd_natCard a
  have h3 : 3 ∣ Nat.card G := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : orderOf b' = 3 := orderOf_eq_prime hb'3 hb'1
    exact this ▸ orderOf_dvd_natCard b'
  have hpos : 0 < Nat.card G := Nat.card_pos
  have hG : Nat.card G = 21 := by omega
  refine ⟨hG, ⟨MulEquiv.ofBijective F ?_⟩⟩
  exact (Nat.bijective_iff_surjective_and_card F).mpr ⟨hsurj, by rw [h21, hG]⟩

/-- x.grp.zoo.small-nonabelian-semidirect-products.11.solution -/
theorem solution11 (G : Type*) [Group G] (a b : G) (hgen : Subgroup.closure {a, b} = ⊤)
    (ha : orderOf a = 7) (hb : b ^ 3 = 1) (hb1 : b ≠ 1) (hrel : b * a * b⁻¹ = a ^ 4) :
    Nat.card G = 21 ∧ Nonempty (G ≃* C73) := by
  obtain ⟨h21, ⟨e⟩⟩ := recognise G a b hgen ha hb hb1 hrel
  have ht : t 7 ∈ C73 := Subgroup.subset_closure (by simp)
  have hm : aff two7 0 ∈ C73 := Subgroup.subset_closure (by simp)
  let a0 : C73 := ⟨t 7, ht⟩
  let b0 : C73 := ⟨aff two7 0, hm⟩ ^ 2
  have hb0 : (b0 : Perm (ZMod 7)) = aff (two7 ^ 2) 0 := by
    change (aff two7 0) ^ 2 = _
    rw [pow_two, aff_mul, pow_two, mul_zero, add_zero]
  have hgen0 : Subgroup.closure {a0, b0} = ⊤ := by
    have hm3 : (⟨aff two7 0, hm⟩ : C73) ^ 3 = 1 := by
      apply Subtype.ext
      change (aff two7 0) ^ 3 = 1
      decide
    have hbb : b0 ^ 2 = ⟨aff two7 0, hm⟩ := by
      change (_ ^ 2) ^ 2 = _
      rw [← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_add, hm3, one_mul, pow_one]
    have htop : Subgroup.closure (((↑) : C73 → Perm (ZMod 7)) ⁻¹' {t 7, aff two7 0}) = ⊤ :=
      Subgroup.closure_closure_coe_preimage
    rw [eq_top_iff, ← htop, Subgroup.closure_le]
    rintro x (hx | hx)
    · have : x = a0 := Subtype.ext hx
      subst this
      exact Subgroup.subset_closure (by simp)
    · have : x = b0 ^ 2 := by rw [hbb]; exact Subtype.ext hx
      rw [this]
      exact pow_mem (Subgroup.subset_closure (by simp)) 2
  have ha0 : orderOf a0 = 7 := by
    apply orderOf_eq_prime
    · apply Subtype.ext
      change (t 7) ^ 7 = 1
      decide
    · intro h
      have : t 7 = 1 := congrArg Subtype.val h
      exact absurd this (by decide)
  have hb03 : b0 ^ 3 = 1 := by
    apply Subtype.ext
    change ((aff two7 0) ^ 2) ^ 3 = 1
    decide
  have hb01 : b0 ≠ 1 := by
    intro h
    have : (aff two7 0) ^ 2 = 1 := congrArg Subtype.val h
    exact absurd this (by decide)
  have hrel0 : b0 * a0 * b0⁻¹ = a0 ^ 4 := by
    apply Subtype.ext
    change (b0 : Perm (ZMod 7)) * t 7 * (b0 : Perm (ZMod 7))⁻¹ = t 7 ^ 4
    rw [hb0, conj_t_aff, t_pow]
    congr 1
  obtain ⟨-, ⟨e0⟩⟩ := recognise C73 a0 b0 hgen0 ha0 hb03 hb01 hrel0
  exact ⟨h21, ⟨e.symm.trans e0⟩⟩

/-! ### Exercise 10 -/

def two5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
/-- `x ↦ -x`, the image of the generator under `φ`. -/
def phi : Cy 4 →* MulAut (Cy 5) := (uAut 5).comp (cyc 4 (-1) (by decide))
/-- `x ↦ 2x`, the image of the generator under `ψ`. -/
def psi : Cy 4 →* MulAut (Cy 5) := (uAut 5).comp (cyc 4 two5 (by decide))

def dicMap : QuaternionGroup 5 → Cy 5 ⋊[phi] Cy 4
  | .a i => ⟨Multiplicative.ofAdd (i.val : ZMod 5), Multiplicative.ofAdd (2 * (i.val : ZMod 4))⟩
  | .xa i => inr (Multiplicative.ofAdd 1) *
      ⟨Multiplicative.ofAdd (i.val : ZMod 5), Multiplicative.ofAdd (2 * (i.val : ZMod 4))⟩

def f20Map (x : Cy 5 ⋊[psi] Cy 4) : Perm (ZMod 5) := aff (two5 ^ x.right.toAdd.val) x.left.toAdd

/-- One of the two moves of step (5). -/
inductive Move : (Cy 4 →* MulAut (Cy 5)) → (Cy 4 →* MulAut (Cy 5)) → Prop
  | relabel (ρ : Cy 4 →* MulAut (Cy 5)) (σ : Cy 4 ≃* Cy 4) : Move ρ (ρ.comp σ.toMonoidHom)
  | conjugate (ρ : Cy 4 →* MulAut (Cy 5)) (α : MulAut (Cy 5)) :
      Move ρ ((MulAut.conj α).toMonoidHom.comp ρ)

/-- x.grp.zoo.small-nonabelian-semidirect-products.10.solution -/
theorem solution10 :
    -- step (1)
    Function.Bijective (uAut 5) ∧ Nat.card (MulAut (Cy 5)) = 4 ∧
      Subgroup.zpowers (uAut 5 two5) = ⊤ ∧
    -- step (2), with `Dic₅ = QuaternionGroup 5`
    Nonempty (QuaternionGroup 5 ≃* Cy 5 ⋊[phi] Cy 4) ∧
    -- step (3), with `F₂₀` the maps `x ↦ c x + k`
    Nonempty (Cy 5 ⋊[psi] Cy 4 ≃* GU (⊤ : Subgroup (ZMod 5)ˣ)) ∧
    -- step (4)
    phi ≠ 1 ∧ psi ≠ 1 ∧
    -- step (5), first half
    (∀ (ρ ρ' : Cy 4 →* MulAut (Cy 5)), Move ρ ρ' →
      Nonempty (Cy 5 ⋊[ρ'] Cy 4 ≃* Cy 5 ⋊[ρ] Cy 4)) ∧
    -- step (5), second half is false
    (∀ σ : Cy 4 ≃* Cy 4, (∀ g, σ g = g) ∨ (∀ g, σ g = g⁻¹)) ∧
    (∀ α β : MulAut (Cy 5), α * β * α⁻¹ = β) ∧
    Nat.card psi.range = 4 ∧ Nat.card phi.range = 2 ∧
    ¬ Relation.ReflTransGen Move psi phi ∧
    -- the conclusion is false
    Subgroup.center (GU (⊤ : Subgroup (ZMod 5)ˣ)) = ⊥ ∧
    Nat.card (Subgroup.center (QuaternionGroup 5)) = 2 ∧
    ¬ Nonempty (QuaternionGroup 5 ≃* GU (⊤ : Subgroup (ZMod 5)ˣ)) := by
  have hbij := uAut_bij 5
  have hcard : Nat.card (MulAut (Cy 5)) = 4 := by
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, ZMod.card_units]
  have hgen : ∀ u : (ZMod 5)ˣ, ∃ n : ℕ, two5 ^ n = u := by
    intro u
    have : ∀ u : (ZMod 5)ˣ, ∃ n : Fin 4, two5 ^ n.val = u := by decide
    obtain ⟨n, hn⟩ := this u
    exact ⟨_, hn⟩
  have hz : Subgroup.zpowers (uAut 5 two5) = ⊤ := by
    rw [eq_top_iff]
    intro α _
    obtain ⟨u, rfl⟩ := hbij.2 α
    obtain ⟨n, rfl⟩ := hgen u
    rw [map_pow]
    exact Subgroup.npow_mem_zpowers _ _
  have hdic : Nonempty (QuaternionGroup 5 ≃* Cy 5 ⋊[phi] Cy 4) := by
    have hm : ∀ x y, dicMap (x * y) = dicMap x * dicMap y := by decide +kernel
    have hi : Function.Injective dicMap := by
      unfold Function.Injective; decide +kernel
    have hc : Fintype.card (QuaternionGroup 5) = Fintype.card (Cy 5 ⋊[phi] Cy 4) := by
      decide +kernel
    exact ⟨MulEquiv.ofBijective (MonoidHom.mk' dicMap hm)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hi, hc⟩)⟩
  have hf : Nonempty (Cy 5 ⋊[psi] Cy 4 ≃* GU (⊤ : Subgroup (ZMod 5)ˣ)) := by
    have hm : ∀ x y, f20Map (x * y) = f20Map x * f20Map y := by decide +kernel
    have hmem : ∀ x, f20Map x ∈ GU (⊤ : Subgroup (ZMod 5)ˣ) := fun x =>
      ⟨_, Subgroup.mem_top _, _, rfl⟩
    have hi : Function.Injective f20Map := by
      unfold Function.Injective; decide +kernel
    let F : Cy 5 ⋊[psi] Cy 4 →* GU (⊤ : Subgroup (ZMod 5)ˣ) :=
      MonoidHom.mk' (fun x => ⟨f20Map x, hmem x⟩) (fun x y => Subtype.ext (hm x y))
    have hFi : Function.Injective F := fun x y h => hi (congrArg Subtype.val h)
    have : Finite (GU (⊤ : Subgroup (ZMod 5)ˣ)) := inferInstance
    refine ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr ⟨hFi, ?_⟩)⟩
    rw [card_top_GU, Nat.card_eq_fintype_card]
    decide +kernel
  have hphi1 : phi (Multiplicative.ofAdd 1) = uAut 5 (-1) := by
    change uAut 5 ((-1) ^ (1 : ZMod 4).val) = _
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have hpsi1 : psi (Multiplicative.ofAdd 1) = uAut 5 two5 := by
    change uAut 5 (two5 ^ (1 : ZMod 4).val) = _
    rw [show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have gen4 : ∀ g : Cy 4, g = Multiplicative.ofAdd 1 ^ g.toAdd.val := by decide
  have range_eq : ∀ ρ : Cy 4 →* MulAut (Cy 5), ρ.range = Subgroup.zpowers (ρ (Multiplicative.ofAdd 1)) := by
    intro ρ
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [gen4 g, map_pow]
      exact Subgroup.npow_mem_zpowers _ _
    · exact Subgroup.zpowers_le.mpr ⟨_, rfl⟩
  have o2 : orderOf two5 = 4 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨by decide, fun m hm h0 => ?_⟩
    interval_cases m <;> decide
  have om1 : orderOf (-1 : (ZMod 5)ˣ) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (by decide) (by decide)
  have rpsi : Nat.card psi.range = 4 := by
    rw [range_eq, Nat.card_zpowers, hpsi1, orderOf_injective _ hbij.1, o2]
  have rphi : Nat.card phi.range = 2 := by
    rw [range_eq, Nat.card_zpowers, hphi1, orderOf_injective _ hbij.1, om1]
  have comm : ∀ α β : MulAut (Cy 5), α * β * α⁻¹ = β := by
    intro α β
    obtain ⟨u, rfl⟩ := hbij.2 α
    obtain ⟨v, rfl⟩ := hbij.2 β
    rw [← map_inv, ← map_mul, ← map_mul, mul_comm u, mul_inv_cancel_right]
  have move_range : ∀ ρ ρ', Move ρ ρ' → ρ'.range = ρ.range := by
    intro ρ ρ' h
    cases h with
    | relabel σ =>
      ext x
      constructor
      · rintro ⟨g, rfl⟩; exact ⟨σ g, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨σ.symm g, by simp⟩
    | conjugate α =>
      have : (MulAut.conj α).toMonoidHom.comp ρ = ρ :=
        MonoidHom.ext (fun g => comm α (ρ g))
      rw [this]
  have hcf : Subgroup.center (GU (⊤ : Subgroup (ZMod 5)ˣ)) = ⊥ := by
    rw [eq_bot_iff]
    intro x h
    obtain ⟨σ, c, _, k, rfl⟩ := x
    rw [Subgroup.mem_bot]
    have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.mp h (el ⊤ 1 1))
    have h2 := congrArg Subtype.val (Subgroup.mem_center_iff.mp h (el ⊤ ⟨two5, Subgroup.mem_top _⟩ 0))
    change aff 1 1 * aff c k = aff c k * aff 1 1 at h1
    change aff two5 0 * aff c k = aff c k * aff two5 0 at h2
    rw [aff_mul, aff_mul] at h1 h2
    have e1 := (aff_inj h1).2
    have e2 := (aff_inj h2).2
    have hc : c = 1 := by
      apply Units.ext
      simp at e1
      rw [Units.val_one]
      rw [add_comm] at e1
      exact (add_right_cancel e1).symm
    have hk : k = 0 := by
      have : (two5 : ZMod 5) = 2 := rfl
      rw [this] at e2
      simp at e2
      linear_combination e2
    subst hc hk
    exact Subtype.ext aff_one
  have hcq : Nat.card (Subgroup.center (QuaternionGroup 5)) = 2 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  refine ⟨hbij, hcard, hz, hdic, hf, ?_, ?_, ?_, ?_, comm, rpsi, rphi, ?_, hcf, hcq, ?_⟩
  · intro h; rw [h, MonoidHom.range_one] at rphi; simp at rphi
  · intro h; rw [h, MonoidHom.range_one] at rpsi; simp at rpsi
  · intro ρ ρ' h
    cases h with
    | relabel σ =>
      exact ⟨SemidirectProduct.congr (MulEquiv.refl _) σ (fun g => by ext x; rfl)⟩
    | conjugate α =>
      refine ⟨SemidirectProduct.congr α.symm (MulEquiv.refl _) (fun g => ?_)⟩
      ext x
      change α.symm ((α * ρ g * α⁻¹) x) = ρ g (α.symm x)
      simp [MulAut.mul_apply, MulAut.inv_apply]
  · intro σ
    have hd : ∀ y : Cy 4, orderOf y = orderOf (Multiplicative.ofAdd (1 : ZMod 4)) →
        y = Multiplicative.ofAdd 1 ∨ y = (Multiplicative.ofAdd 1)⁻¹ := by
      intro y hy
      have o4 : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
        rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
      rw [o4] at hy
      have key : ∀ y : Cy 4, y ^ 2 ≠ 1 →
          y = Multiplicative.ofAdd 1 ∨ y = (Multiplicative.ofAdd 1)⁻¹ := by decide
      apply key
      intro h
      have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one h)
      omega
    rcases hd (σ (Multiplicative.ofAdd 1)) (MulEquiv.orderOf_eq σ _) with h | h
    · left
      intro g
      rw [gen4 g, map_pow, h]
    · right
      intro g
      rw [gen4 g, map_pow, h, inv_pow]
  · intro h
    have : ∀ ρ, Relation.ReflTransGen Move psi ρ → ρ.range = psi.range := by
      intro ρ hρ
      induction hρ with
      | refl => rfl
      | tail _ hm ih => rw [move_range _ _ hm, ih]
    have := this phi h
    rw [this, rpsi] at rphi
    omega
  · rintro ⟨e⟩
    have : Nat.card (Subgroup.center (QuaternionGroup 5))
        = Nat.card (Subgroup.center (GU (⊤ : Subgroup (ZMod 5)ˣ))) :=
      Nat.card_congr (Subgroup.centerCongr e).toEquiv
    rw [hcq, hcf, Subgroup.card_bot] at this
    omega

/-! ### The Heisenberg group -/

/-- The matrix `U(a, b, c)`. -/
def U {R : Type*} [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, a, c; 0, 1, b; 0, 0, 1]

lemma U_mul {R : Type*} [CommRing R] (a b c a' b' c' : R) :
    U a b c * U a' b' c' = U (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- x.grp.zoo.small-nonabelian-semidirect-products.08.solution -/
theorem solution08 {R : Type*} [CommRing R] (a b c : R) (n : ℕ)
    (ih : U a b c ^ n = U (n * a) (n * b) (n * c + (n.choose 2 : R) * (a * b))) :
    U a b c ^ (n + 1) = U (n * a) (n * b) (n * c + (n.choose 2 : R) * (a * b)) * U a b c ∧
    U (n * a) (n * b) (n * c + (n.choose 2 : R) * (a * b)) * U a b c
      = U ((n + 1) * a) ((n + 1) * b) (n * c + (n.choose 2 : R) * (a * b) + c + n * a * b) ∧
    U ((n + 1) * a) ((n + 1) * b) (n * c + (n.choose 2 : R) * (a * b) + c + n * a * b)
      = U ((n + 1) * a) ((n + 1) * b) ((n + 1) * c + ((n + 1).choose 2 : R) * (a * b)) := by
  refine ⟨by rw [pow_succ, ih], ?_, ?_⟩
  · rw [U_mul]; congr 1 <;> ring
  · have : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    congr 1
    rw [this]; push_cast; ring

/-- The Heisenberg group, with the product rule (H1); `toM` shows that it is the matrix group. -/
@[ext] structure Hp (R : Type*) where
  a : R
  b : R
  c : R
  deriving DecidableEq

instance {R : Type*} [CommRing R] : Group (Hp R) where
  mul x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩
  one := ⟨0, 0, 0⟩
  inv x := ⟨-x.a, -x.b, -x.c + x.a * x.b⟩
  mul_assoc x y z := by
    refine Hp.ext ?_ ?_ ?_
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change x.c + y.c + x.a * y.b + z.c + (x.a + y.a) * z.b
        = x.c + (y.c + z.c + y.a * z.b) + x.a * (y.b + z.b)
      ring
  one_mul x := by
    refine Hp.ext ?_ ?_ ?_
    · exact zero_add _
    · exact zero_add _
    · change 0 + x.c + 0 * x.b = x.c
      ring
  mul_one x := by
    refine Hp.ext ?_ ?_ ?_
    · exact add_zero _
    · exact add_zero _
    · change x.c + 0 + x.a * 0 = x.c
      ring
  inv_mul_cancel x := by
    refine Hp.ext ?_ ?_ ?_
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change -x.c + x.a * x.b + x.c + -x.a * x.b = 0
      ring

/-- The faithful matrix form of `Hp`. -/
def toM (R : Type*) [CommRing R] : Hp R →* Matrix (Fin 3) (Fin 3) R where
  toFun x := U x.a x.b x.c
  map_one' := by
    change U 0 0 0 = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U]
  map_mul' x y := by rw [U_mul]; rfl

lemma toM_injective (R : Type*) [CommRing R] : Function.Injective (toM R) := by
  intro x y h
  refine Hp.ext ?_ ?_ ?_
  · simpa [toM, U] using congrFun (congrFun h 0) 1
  · simpa [toM, U] using congrFun (congrFun h 1) 2
  · simpa [toM, U] using congrFun (congrFun h 0) 2

def hpEquiv (R : Type*) : Hp R ≃ R × R × R where
  toFun x := (x.a, x.b, x.c)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {R : Type*} [Fintype R] : Fintype (Hp R) := Fintype.ofEquiv _ (hpEquiv R).symm

/-! ### Exercise 9 -/

/-- x.grp.zoo.small-nonabelian-semidirect-products.09.solution -/
theorem solution09 (p : ℕ) [Fact p.Prime] :
    Function.Injective (toM (ZMod p)) ∧
    (∀ x : Hp (ZMod p), toM (ZMod p) x = U x.a x.b x.c) ∧
    -- line C
    (∀ a b c : ZMod p, U a b c * U 0 1 0 = U a (b + 1) (c + a) ∧
      U 0 1 0 * U a b c = U a (b + 1) c ∧ (U a b c * U 0 1 0 = U 0 1 0 * U a b c → a = 0)) ∧
    -- line D
    (∀ b c : ZMod p, U 0 b c * U 1 0 0 = U 1 b c ∧ U 1 0 0 * U 0 b c = U 1 b (c + b) ∧
      (U 0 b c * U 1 0 0 = U 1 0 0 * U 0 b c → b = 0)) ∧
    -- line A
    (∀ z a b c : ZMod p, U 0 0 z * U a b c = U a b (c + z) ∧ U a b c * U 0 0 z = U a b (c + z)) ∧
    -- lines E and F
    (∀ x : Hp (ZMod p), x ∈ Subgroup.center (Hp (ZMod p)) ↔ x.a = 0 ∧ x.b = 0) ∧
    Nat.card (Subgroup.center (Hp (ZMod p))) = p ∧
    -- line G is false
    Nonempty (Hp (ZMod p) ⧸ Subgroup.center (Hp (ZMod p)) ≃* Cy p × Cy p) ∧
    ¬ IsCyclic (Hp (ZMod p) ⧸ Subgroup.center (Hp (ZMod p))) ∧
    (∃ x y : Hp (ZMod p), x * y ≠ y * x) ∧
    -- line H is false as a general statement
    (∃ (A : Type) (_ : CommGroup A), Nat.card A = p ^ 3 ∧ Subgroup.center A = ⊤) := by
  have hC : ∀ a b c : ZMod p, U a b c * U 0 1 0 = U a (b + 1) (c + a) ∧
      U 0 1 0 * U a b c = U a (b + 1) c ∧ (U a b c * U 0 1 0 = U 0 1 0 * U a b c → a = 0) := by
    intro a b c
    have h1 : U a b c * U 0 1 0 = U a (b + 1) (c + a) := by rw [U_mul]; congr 1 <;> ring
    have h2 : U 0 1 0 * U a b c = U a (b + 1) c := by rw [U_mul]; congr 1 <;> ring
    refine ⟨h1, h2, fun h => ?_⟩
    rw [h1, h2] at h
    have := congrFun (congrFun h 0) 2
    simpa [U] using this
  have hD : ∀ b c : ZMod p, U 0 b c * U 1 0 0 = U 1 b c ∧ U 1 0 0 * U 0 b c = U 1 b (c + b) ∧
      (U 0 b c * U 1 0 0 = U 1 0 0 * U 0 b c → b = 0) := by
    intro b c
    have h1 : U 0 b c * U 1 0 0 = U 1 b c := by rw [U_mul]; congr 1 <;> ring
    have h2 : U 1 0 0 * U 0 b c = U 1 b (c + b) := by rw [U_mul]; congr 1 <;> ring
    refine ⟨h1, h2, fun h => ?_⟩
    rw [h1, h2] at h
    have := congrFun (congrFun h 0) 2
    simpa [U] using this
  have hmul : ∀ x y : Hp (ZMod p), x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + x.a * y.b⟩ :=
    fun _ _ => rfl
  have hcen : ∀ x : Hp (ZMod p), x ∈ Subgroup.center (Hp (ZMod p)) ↔ x.a = 0 ∧ x.b = 0 := by
    intro x
    rw [Subgroup.mem_center_iff]
    constructor
    · intro h
      have h1 := congrArg Hp.c (h ⟨0, 1, 0⟩)
      have h2 := congrArg Hp.c (h ⟨1, 0, 0⟩)
      simp [hmul] at h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨ha, hb⟩ g
      rw [hmul, hmul, ha, hb]
      refine Hp.ext ?_ ?_ ?_
      · change g.a + 0 = 0 + g.a
        ring
      · change g.b + 0 = 0 + g.b
        ring
      · change g.c + x.c + g.a * 0 = x.c + g.c + 0 * g.b
        ring
  have hcard : Nat.card (Subgroup.center (Hp (ZMod p))) = p := by
    have e : Subgroup.center (Hp (ZMod p)) ≃ ZMod p :=
      { toFun := fun x => x.1.c
        invFun := fun z => ⟨⟨0, 0, z⟩, (hcen _).mpr ⟨rfl, rfl⟩⟩
        left_inv := fun x => by
          obtain ⟨ha, hb⟩ := (hcen _).mp x.2
          exact Subtype.ext (Hp.ext ha.symm hb.symm rfl)
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_zmod]
  let π : Hp (ZMod p) →* Cy p × Cy p :=
    MonoidHom.mk' (fun x => (Multiplicative.ofAdd x.a, Multiplicative.ofAdd x.b)) (fun _ _ => rfl)
  have hπ : Function.Surjective π := fun y => ⟨⟨y.1.toAdd, y.2.toAdd, 0⟩, rfl⟩
  have hker : π.ker = Subgroup.center (Hp (ZMod p)) := by
    ext x
    rw [MonoidHom.mem_ker, hcen]
    exact Prod.ext_iff
  have eq : Hp (ZMod p) ⧸ Subgroup.center (Hp (ZMod p)) ≃* Cy p × Cy p :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ)
  have hp : p.Prime := Fact.out
  have hnc : ¬ IsCyclic (Cy p × Cy p) := by
    intro h
    have he : Monoid.exponent (Cy p × Cy p) ∣ p := by
      apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x
      have : ∀ y : Cy p, y ^ p = 1 := by
        intro y
        apply Multiplicative.toAdd.injective
        simp
      exact Prod.ext (this _) (this _)
    rw [IsCyclic.exponent_eq_card, Nat.card_prod] at he
    have hc : Nat.card (Cy p) = p := Nat.card_zmod p
    rw [hc] at he
    have := Nat.le_of_dvd hp.pos he
    have h2 := Nat.mul_le_mul_right p hp.two_le
    have := hp.two_le
    omega
  refine ⟨toM_injective _, fun _ => rfl, hC, hD, ?_, hcen, hcard, ⟨eq⟩, ?_, ?_, ?_⟩
  · intro z a b c
    constructor <;> rw [U_mul] <;> congr 1 <;> ring
  · intro h
    exact hnc (isCyclic_of_surjective eq.toMonoidHom eq.surjective)
  · refine ⟨⟨1, 0, 0⟩, ⟨0, 1, 0⟩, fun h => ?_⟩
    have := congrArg Hp.c h
    simp [hmul] at this
  · refine ⟨Cy (p ^ 3), inferInstance, Nat.card_zmod _, CommGroup.center_eq_top⟩

/-! ### Exercise 13 -/

lemma card_subgroups_eq {G : Type*} [Group G] (n : ℕ) (S : Finset (Finset G))
    (hall : ∀ K : Subgroup G, Nat.card K = n → ∃ s ∈ S, (K : Set G) = s)
    (hS : ∀ s ∈ S, s.card = n ∧ (1 : G) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) ∧ ∀ x ∈ s, x⁻¹ ∈ s) :
    Nat.card {K : Subgroup G // Nat.card K = n} = S.card := by
  let mk : S → {K : Subgroup G // Nat.card K = n} := fun s =>
    ⟨{ carrier := (s.1 : Set G)
       one_mem' := (hS s.1 s.2).2.1
       mul_mem' := fun hx hy => (hS s.1 s.2).2.2.1 _ hx _ hy
       inv_mem' := fun hx => (hS s.1 s.2).2.2.2 _ hx },
     (Nat.card_eq_finsetCard s.1).trans (hS s.1 s.2).1⟩
  have hb : Function.Bijective mk := by
    constructor
    · intro s s' h
      have := congrArg (fun K : {K : Subgroup G // Nat.card K = n} => (K.1 : Set G)) h
      exact Subtype.ext (Finset.coe_injective this)
    · rintro ⟨K, hK⟩
      obtain ⟨s, hs, h⟩ := hall K hK
      exact ⟨⟨s, hs⟩, Subtype.ext (SetLike.coe_injective h.symm)⟩
  rw [← Nat.card_congr (Equiv.ofBijective mk hb), Nat.card_eq_finsetCard]

lemma coe_eq_of_subset {G : Type*} [Group G] [Finite G] (K : Subgroup G) (s : Finset G)
    (h : ∀ x ∈ s, x ∈ K) (hc : s.card = Nat.card K) : (K : Set G) = s := by
  refine (Set.eq_of_subset_of_ncard_le (s := (s : Set G)) h ?_ (Set.toFinite _)).symm
  rw [Set.ncard_coe_finset, hc, ← Nat.card_coe_set_eq]
  rfl

abbrev H3 := Hp (ZMod 3)

def z3 : H3 := ⟨0, 0, 1⟩
def set3 (x : H3) : Finset H3 := {1, x, x * x}
def set9 (x : H3) : Finset H3 :=
  (Finset.univ : Finset (Fin 3 × Fin 3)).image (fun i => x ^ i.1.val * z3 ^ i.2.val)
def S3 : Finset (Finset H3) := (Finset.univ.filter (· ≠ 1)).image set3
def S9 : Finset (Finset H3) :=
  (Finset.univ.filter (fun x : H3 => ¬ (x.a = 0 ∧ x.b = 0))).image set9

lemma H3_f3 : ∀ x : H3, x ≠ 1 → (set3 x).card = 3 := by decide +kernel

lemma H3_c3 : ∀ x : H3, (1 : H3) ∈ set3 x ∧ (∀ u ∈ set3 x, ∀ v ∈ set3 x, u * v ∈ set3 x) ∧
    ∀ u ∈ set3 x, u⁻¹ ∈ set3 x := by decide +kernel

lemma H3_hS3 : ∀ s ∈ S3, s.card = 3 ∧ (1 : H3) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) ∧
    ∀ x ∈ s, x⁻¹ ∈ s := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨H3_f3 x (Finset.mem_filter.mp hx).2, H3_c3 x⟩

lemma H3_f9 : ∀ x : H3, ¬ (x.a = 0 ∧ x.b = 0) → (set9 x).card = 9 := by decide +kernel

lemma H3_c9 : ∀ x : H3, (1 : H3) ∈ set9 x ∧ (∀ u ∈ set9 x, ∀ v ∈ set9 x, u * v ∈ set9 x) ∧
    ∀ u ∈ set9 x, u⁻¹ ∈ set9 x := by decide +kernel

lemma H3_hS9 : ∀ s ∈ S9, s.card = 9 ∧ (1 : H3) ∈ s ∧ (∀ x ∈ s, ∀ y ∈ s, x * y ∈ s) ∧
    ∀ x ∈ s, x⁻¹ ∈ s := by
  intro s hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
  exact ⟨H3_f9 x (Finset.mem_filter.mp hx).2, H3_c9 x⟩

lemma H3_key : ∀ y : H3, (∀ u ∈ set3 y, ∀ g : H3, g * u * g⁻¹ ∈ set3 y) →
    ∀ u ∈ set3 y, u.a = 0 ∧ u.b = 0 := by decide +kernel

/-- x.grp.zoo.small-nonabelian-semidirect-products.13.solution -/
theorem solution13 :
    Nat.card {K : Subgroup H3 // Nat.card K = 1} = 1 ∧
    Nat.card {K : Subgroup H3 // Nat.card K = 3} = 13 ∧
    Nat.card {K : Subgroup H3 // Nat.card K = 9} = 4 ∧
    Nat.card {K : Subgroup H3 // Nat.card K = 27} = 1 ∧
    Nat.card (Subgroup H3) = 19 ∧
    (∀ K : Subgroup H3, K.Normal ↔
      K = ⊥ ∨ K = Subgroup.center H3 ∨ Nat.card K = 9 ∨ K = ⊤) ∧
    Nat.card (Subgroup.center H3) = 3 ∧
    Nat.card {K : Subgroup H3 // K.Normal} = 7 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG : Nat.card H3 = 27 := by
    rw [Nat.card_eq_fintype_card]; decide +kernel
  have hcenS := solution09 3
  have hmemZ : ∀ x : H3, x ∈ Subgroup.center H3 ↔ x.a = 0 ∧ x.b = 0 := hcenS.2.2.2.2.2.1
  have hZ : Nat.card (Subgroup.center H3) = 3 := hcenS.2.2.2.2.2.2.1
  have h1 : Nat.card {K : Subgroup H3 // Nat.card K = 1} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨⊥, Subgroup.card_bot⟩⟩⟩
    rw [Subgroup.eq_bot_of_card_eq _ x.2, Subgroup.eq_bot_of_card_eq _ y.2]
  have h27 : Nat.card {K : Subgroup H3 // Nat.card K = 27} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Subtype.ext ?_⟩, ⟨⟨⊤, Subgroup.card_top.trans hG⟩⟩⟩
    rw [Subgroup.eq_top_of_card_eq _ (x.2.trans hG.symm),
      Subgroup.eq_top_of_card_eq _ (y.2.trans hG.symm)]
  -- order 3
  have hall3 : ∀ K : Subgroup H3, Nat.card K = 3 → ∃ s ∈ S3, (K : Set H3) = s := by
    intro K hK
    have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨x, hx⟩, hx1⟩ := exists_ne (1 : K)
    have hx1' : x ≠ 1 := fun h => hx1 (Subtype.ext h)
    refine ⟨set3 x, Finset.mem_image.mpr ⟨x, by simpa using hx1', rfl⟩, ?_⟩
    apply coe_eq_of_subset
    · intro y hy
      simp only [set3, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact one_mem _
      · exact hx
      · exact mul_mem hx hx
    · rw [hK, H3_f3 x hx1']
  have h3 : Nat.card {K : Subgroup H3 // Nat.card K = 3} = 13 := by
    rw [card_subgroups_eq 3 S3 hall3 H3_hS3]; decide +kernel
  -- order 9
  have hidx : ∀ K : Subgroup H3, Nat.card K = 9 → K.Normal := by
    intro K hK
    apply Subgroup.normal_of_index_eq_minFac_card
    have := K.card_mul_index
    rw [hK, hG] at this
    rw [hG, show Nat.minFac 27 = 3 by norm_num]
    omega
  have hz9 : ∀ K : Subgroup H3, Nat.card K = 9 → z3 ∈ K := by
    intro K hK
    by_contra hz
    have hn := hidx K hK
    have hab : ∀ x y : K, x * y = y * x := by
      have := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (G := K) (by rw [hK]; rfl)
      exact fun x y => this.is_comm.comm x y
    -- K together with the centre is the whole group
    have htop : K ⊔ Subgroup.center H3 = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      have hdvd : Nat.card (K ⊔ Subgroup.center H3 : Subgroup H3) ∣ 27 :=
        hG ▸ Subgroup.card_subgroup_dvd_card _
      have h9 : 9 ∣ Nat.card (K ⊔ Subgroup.center H3 : Subgroup H3) :=
        hK ▸ Subgroup.card_dvd_of_le le_sup_left
      have hne : Nat.card (K ⊔ Subgroup.center H3 : Subgroup H3) ≠ 9 := by
        intro h
        have : K = K ⊔ Subgroup.center H3 :=
          Subgroup.eq_of_le_of_card_ge le_sup_left (by rw [h, hK])
        apply hz
        rw [this]
        exact Subgroup.mem_sup_right ((hmemZ _).mpr ⟨rfl, rfl⟩)
      have hle := Nat.le_of_dvd (by norm_num) hdvd
      rw [hG]
      obtain ⟨m, hm⟩ := h9
      have : m ≤ 3 := by omega
      interval_cases m
      · rw [hm] at hdvd; norm_num at hdvd
      · omega
      · rw [hm] at hdvd; norm_num at hdvd
      · omega
    have hcomm : ∀ x y : H3, x * y = y * x := by
      intro x y
      have hx : x ∈ K ⊔ Subgroup.center H3 := htop ▸ Subgroup.mem_top _
      have hy : y ∈ K ⊔ Subgroup.center H3 := htop ▸ Subgroup.mem_top _
      obtain ⟨k, hk, z, hz', rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
      obtain ⟨k', hk', w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
      have hkk : Commute k k' := congrArg Subtype.val (hab ⟨k, hk⟩ ⟨k', hk'⟩)
      have hzc : ∀ g, Commute g z := fun g => Subgroup.mem_center_iff.mp hz' g
      have hwc : ∀ g, Commute g w := fun g => Subgroup.mem_center_iff.mp hw g
      exact ((hkk.mul_right (hwc k)).mul_left ((hzc k').symm.mul_right (hwc z))).eq
    obtain ⟨x, y, h⟩ := hcenS.2.2.2.2.2.2.2.2.2.1
    exact h (hcomm x y)
  have hall9 : ∀ K : Subgroup H3, Nat.card K = 9 → ∃ s ∈ S9, (K : Set H3) = s := by
    intro K hK
    have hx : ∃ x ∈ K, ¬ (x.a = 0 ∧ x.b = 0) := by
      by_contra h
      push Not at h
      have hle : K ≤ Subgroup.center H3 := fun x hx => (hmemZ x).mpr (h x hx)
      have := Subgroup.card_dvd_of_le hle
      rw [hK, hZ] at this
      norm_num at this
    obtain ⟨x, hx, hxz⟩ := hx
    refine ⟨_, Finset.mem_image.mpr ⟨x, by simpa using hxz, rfl⟩, ?_⟩
    apply coe_eq_of_subset
    · intro y hy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact mul_mem (pow_mem hx _) (pow_mem (hz9 K hK) _)
    · rw [hK, H3_f9 x hxz]
  have h9 : Nat.card {K : Subgroup H3 // Nat.card K = 9} = 4 := by
    rw [card_subgroups_eq 9 S9 hall9 H3_hS9]; decide +kernel
  have hord : ∀ K : Subgroup H3, Nat.card K = 1 ∨ Nat.card K = 3 ∨ Nat.card K = 9 ∨
      Nat.card K = 27 := by
    intro K
    have : Nat.card K ∣ 3 ^ 3 := by
      have h := Subgroup.card_subgroup_dvd_card K
      rw [hG] at h
      exact h
    obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp this
    interval_cases i <;> simp [h]
  have hnorm : ∀ K : Subgroup H3, K.Normal ↔
      K = ⊥ ∨ K = Subgroup.center H3 ∨ Nat.card K = 9 ∨ K = ⊤ := by
    intro K
    constructor
    · intro hn
      rcases hord K with h | h | h | h
      · exact Or.inl (Subgroup.eq_bot_of_card_eq _ h)
      · refine Or.inr (Or.inl ?_)
        obtain ⟨s, hs, hsK⟩ := hall3 K h
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hs
        set s := set3 y with hsy
        have hmem : ∀ x, x ∈ s ↔ x ∈ K := fun x => by
          rw [← Finset.mem_coe, ← hsK]; rfl
        have hle : K ≤ Subgroup.center H3 := fun x hx => (hmemZ x).mpr
          (H3_key y (fun u hu g => (hmem _).mpr (hn.conj_mem u ((hmem u).mp hu) g)) x
            ((hmem x).mpr hx))
        exact Subgroup.eq_of_le_of_card_ge hle (by rw [h, hZ])
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Subgroup.eq_top_of_card_eq _ (h.trans hG.symm))))
    · rintro (rfl | rfl | h | rfl)
      · infer_instance
      · infer_instance
      · exact hidx K h
      · infer_instance
  have htot : Nat.card (Subgroup H3) = 19 := by
    classical
    have : Finite (Subgroup H3) := Finite.of_injective (fun K => (K : Set H3)) SetLike.coe_injective
    have := Fintype.ofFinite (Subgroup H3)
    have c : ∀ n, (Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = n)).card
        = Nat.card {K : Subgroup H3 // Nat.card K = n} := fun n => by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hu : (Finset.univ : Finset (Subgroup H3))
        = Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = 1)
          ∪ Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = 3)
          ∪ Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = 9)
          ∪ Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = 27) := by
      ext K
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      have := hord K
      tauto
    have dis : ∀ m n : ℕ, m ≠ n → Disjoint
        (Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = m))
        (Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = n)) := by
      intro m n h
      rw [Finset.disjoint_filter]
      intro K _ a b
      exact h (a.symm.trans b)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, hu, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, c, c, c, c, h1, h3, h9, h27]
    · exact dis _ _ (by norm_num)
    · rw [Finset.disjoint_union_left]
      exact ⟨dis _ _ (by norm_num), dis _ _ (by norm_num)⟩
    · rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      exact ⟨⟨dis _ _ (by norm_num), dis _ _ (by norm_num)⟩, dis _ _ (by norm_num)⟩
  refine ⟨h1, h3, h9, h27, htot, hnorm, hZ, ?_⟩
  classical
  have : Finite (Subgroup H3) := Finite.of_injective (fun K => (K : Set H3)) SetLike.coe_injective
  have := Fintype.ofFinite (Subgroup H3)
  have hset : (Finset.univ.filter (fun K : Subgroup H3 => K.Normal))
      = {⊥, Subgroup.center H3, ⊤} ∪ Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = 9) := by
    ext K
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, hnorm]
    tauto
  have cb : Nat.card (⊥ : Subgroup H3) = 1 := Subgroup.card_bot
  have ct : Nat.card (⊤ : Subgroup H3) = 27 := Subgroup.card_top.trans hG
  have n1 : (⊥ : Subgroup H3) ≠ Subgroup.center H3 := by
    intro h; rw [h, hZ] at cb; omega
  have n2 : (⊥ : Subgroup H3) ≠ ⊤ := by
    intro h; rw [h, ct] at cb; omega
  have n3 : Subgroup.center H3 ≠ ⊤ := by
    intro h; rw [h, ct] at hZ; omega
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, Finset.card_union_of_disjoint,
    Finset.card_insert_of_notMem (by simp [n1, n2]), Finset.card_pair n3]
  · have : (Finset.univ.filter (fun K : Subgroup H3 => Nat.card K = 9)).card = 4 := by
      rw [← h9, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [this]
  · rw [Finset.disjoint_left]
    intro K hK h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hK
    rcases hK with rfl | rfl | rfl <;> omega

/-! ### Exercise 15 -/

/-- The multipliers `c` with `c ^ d = 1`. -/
def Ud (p d : ℕ) : Subgroup (ZMod p)ˣ := (powMonoidHom d).ker

lemma mem_Ud {p d : ℕ} (c : (ZMod p)ˣ) : c ∈ Ud p d ↔ c ^ d = 1 := Iff.rfl

lemma card_Ud (p d : ℕ) [Fact p.Prime] (h : d ∣ p - 1) : Nat.card (Ud p d) = d := by
  rw [Ud, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card, ZMod.card_units,
    Nat.gcd_eq_right h]

theorem classes (p : ℕ) [Fact p.Prime] (V : Subgroup (ZMod p)ˣ) (d : ℕ) (hV : Nat.card V = d) :
    Nat.card (ConjClasses (GU V)) = (p - 1) / d + d ∧
    ∀ [Fintype (ConjClasses (GU V))],
      (Finset.univ.val.map (fun C : ConjClasses (GU V) => Nat.card C.carrier))
        = 1 ::ₘ (Multiset.replicate ((p - 1) / d) d + Multiset.replicate (d - 1) p) := by
  classical
  have hp : p.Prime := Fact.out
  have conj : ∀ (a a' : V) (s s' : ZMod p), IsConj (el V a s) (el V a' s') ↔
      a = a' ∧ ∃ c ∈ V, ∃ k : ZMod p, s' = c * s + (1 - (a.1 : ZMod p)) * k := by
    intro a a' s s'
    have mulc : ∀ (c : V) (k : ZMod p), el V c k * el V a s
        = el V a (c.1 * s + (1 - (a.1 : ZMod p)) * k) * el V c k := by
      intro c k
      apply Subtype.ext
      change aff c.1 k * aff a.1 s = aff a.1 _ * aff c.1 k
      rw [aff_mul, aff_mul, mul_comm c.1 a.1]
      congr 1
      ring
    rw [isConj_iff]
    constructor
    · rintro ⟨g, hg⟩
      obtain ⟨⟨c, k⟩, rfl⟩ := (el_bij V).2 g
      rw [mulc, mul_inv_cancel_right] at hg
      have := (el_bij V).1 (a₁ := (a, _)) (a₂ := (a', s')) hg
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp this
      exact ⟨h1, c.1, c.2, k, h2.symm⟩
    · rintro ⟨rfl, c, hc, k, rfl⟩
      exact ⟨el V ⟨c, hc⟩ k, by rw [mulc, mul_inv_cancel_right]⟩
  let ι := Unit ⊕ ((ZMod p)ˣ ⧸ V) ⊕ {c : V // c ≠ 1}
  let rep : ι → GU V := Sum.elim (fun _ => el V 1 0)
    (Sum.elim (fun q => el V 1 (q.out : ZMod p)) (fun c => el V c.1 0))
  let Φ : ι → ConjClasses (GU V) := fun i => ConjClasses.mk (rep i)
  have hne : ∀ c : V, c ≠ 1 → (1 : ZMod p) - (c.1 : ZMod p) ≠ 0 := by
    intro c hc h
    apply hc
    exact Subtype.ext (Units.ext (sub_eq_zero.mp h).symm)
  have hinj : Function.Injective Φ := by
    intro i j h
    have h' : IsConj (rep i) (rep j) := ConjClasses.mk_eq_mk_iff_isConj.mp h
    rcases i with i | q | c <;> rcases j with j | q' | c' <;>
      simp only [rep, Sum.elim_inl, Sum.elim_inr] at h' <;> rw [conj] at h' <;>
      obtain ⟨ha, c0, hc0, k, hk⟩ := h'
    · simp at hk
    · exact absurd ha.symm c'.2
    · simp at hk
    · simp at hk
      have : q'.out = c0 * q.out := Units.ext hk
      have e : q = q' := by
        rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q']
        apply QuotientGroup.eq.mpr
        rw [this, mul_comm c0, inv_mul_cancel_left]
        exact hc0
      rw [e]
    · exact absurd ha.symm c'.2
    · exact absurd ha c.2
    · exact absurd ha c.2
    · exact congrArg (fun x => Sum.inr (Sum.inr x)) (Subtype.ext ha)
  have hsurj : Function.Surjective Φ := by
    intro C
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective C
    obtain ⟨⟨a, s⟩, rfl⟩ := (el_bij V).2 g
    dsimp only
    by_cases ha : a = 1
    · subst ha
      by_cases hs : s = 0
      · subst hs
        exact ⟨Sum.inl (), rfl⟩
      · set u : (ZMod p)ˣ := Units.mk0 s hs with hu
        obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul V u
        refine ⟨Sum.inr (Sum.inl (QuotientGroup.mk u)), ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
        change IsConj (el V 1 _) (el V 1 s)
        rw [conj]
        refine ⟨rfl, (h.1)⁻¹, inv_mem h.2, 0, ?_⟩
        rw [hh, mul_zero, add_zero, ← Units.val_mul, mul_comm u, inv_mul_cancel_left]
        rfl
    · refine ⟨Sum.inr (Sum.inr ⟨a, ha⟩), ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
      change IsConj (el V a 0) (el V a s)
      rw [conj]
      refine ⟨rfl, 1, one_mem _, s / (1 - (a.1 : ZMod p)), ?_⟩
      rw [mul_zero, zero_add, mul_div_cancel₀ _ (hne a ha)]
  let e : ι ≃ ConjClasses (GU V) := Equiv.ofBijective Φ ⟨hinj, hsurj⟩
  have cq : Nat.card ((ZMod p)ˣ ⧸ V) = (p - 1) / d := by
    have := V.card_eq_card_quotient_mul_card_subgroup
    rw [hV, Nat.card_eq_fintype_card, ZMod.card_units] at this
    have hd : 0 < d := hV ▸ Nat.card_pos
    exact (Nat.div_eq_of_eq_mul_left hd this).symm
  have cn : Nat.card {c : V // c ≠ 1} = d - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, hV]
  have size : ∀ i : ι, Nat.card (Φ i).carrier
      = Sum.elim (fun _ => 1) (Sum.elim (fun _ => d) (fun _ => p)) i := by
    have mem : ∀ (i : ι) (x : GU V), x ∈ (Φ i).carrier ↔ IsConj (rep i) x := by
      intro i x
      rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm]
      exact ConjClasses.mk_eq_mk_iff_isConj
    rintro (i | q | c)
    · have : (Φ (Sum.inl i)).carrier = {el V 1 0} := by
        ext x
        obtain ⟨⟨a, s⟩, rfl⟩ := (el_bij V).2 x
        rw [mem, Set.mem_singleton_iff]
        change IsConj (el V 1 0) (el V a s) ↔ el V a s = el V 1 0
        rw [conj]
        constructor
        · rintro ⟨rfl, c, -, k, hk⟩
          simp at hk
          rw [hk]
        · intro h
          have := (el_bij V).1 (a₁ := (a, s)) (a₂ := (1, 0)) h
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp this
          exact ⟨rfl, 1, one_mem _, 0, by simp⟩
      rw [this]
      simp
    · have : (Φ (Sum.inr (Sum.inl q))).carrier
          = Set.range (fun c : V => el V 1 ((c.1 : ZMod p) * q.out)) := by
        ext x
        obtain ⟨⟨a, s⟩, rfl⟩ := (el_bij V).2 x
        rw [mem, Set.mem_range]
        change IsConj (el V 1 _) (el V a s) ↔ ∃ y : V, el V 1 _ = el V a s
        rw [conj]
        constructor
        · rintro ⟨rfl, c, hc, k, hk⟩
          refine ⟨⟨c, hc⟩, ?_⟩
          simp at hk
          rw [hk]
        · rintro ⟨y, h⟩
          have := (el_bij V).1 (a₁ := (1, _)) (a₂ := (a, s)) h
          obtain ⟨h1, h2⟩ := Prod.ext_iff.mp this
          exact ⟨h1, y.1, y.2, 0, by rw [mul_zero, add_zero]; exact h2.symm⟩
      rw [this, Nat.card_range_of_injective, hV]
      · rfl
      intro x y h
      have := (el_bij V).1 (a₁ := (1, _)) (a₂ := (1, _)) h
      have h2 := (Prod.ext_iff.mp this).2
      exact Subtype.ext (Units.ext (mul_right_cancel₀ q.out.ne_zero h2))
    · have : (Φ (Sum.inr (Sum.inr c))).carrier = Set.range (fun k : ZMod p => el V c.1 k) := by
        ext x
        obtain ⟨⟨a, s⟩, rfl⟩ := (el_bij V).2 x
        rw [mem, Set.mem_range]
        change IsConj (el V c.1 0) (el V a s) ↔ ∃ k, el V c.1 k = el V a s
        rw [conj]
        constructor
        · rintro ⟨rfl, -⟩
          exact ⟨s, rfl⟩
        · rintro ⟨k, h⟩
          have := (el_bij V).1 (a₁ := (c.1, k)) (a₂ := (a, s)) h
          obtain ⟨h1, -⟩ := Prod.ext_iff.mp this
          refine ⟨h1, 1, one_mem _, s / (1 - (c.1.1 : ZMod p)), ?_⟩
          rw [mul_zero, zero_add, mul_div_cancel₀ _ (hne c.1 c.2)]
      rw [this, Nat.card_range_of_injective, Nat.card_zmod]
      · rfl
      intro x y h
      have := (el_bij V).1 (a₁ := (c.1, x)) (a₂ := (c.1, y)) h
      exact (Prod.ext_iff.mp this).2
  refine ⟨?_, ?_⟩
  · have hd : 0 < d := hV ▸ Nat.card_pos
    rw [← Nat.card_congr e, Nat.card_sum, Nat.card_sum, cq, cn, Nat.card_unique]
    omega
  · intro _
    have hmap : (Finset.univ : Finset (ConjClasses (GU V))) = Finset.univ.map e.toEmbedding :=
      (Finset.map_univ_equiv e).symm
    rw [hmap, Finset.map_val, Multiset.map_map]
    have hf : ((fun C : ConjClasses (GU V) => Nat.card C.carrier) ∘ e.toEmbedding)
        = Sum.elim (fun _ => 1) (Sum.elim (fun _ => d) (fun _ => p)) := funext size
    rw [hf]
    have split : ∀ (α β : Type) [Fintype α] [Fintype β] (f : α → ℕ) (g : β → ℕ),
        (Finset.univ : Finset (α ⊕ β)).val.map (Sum.elim f g)
          = Finset.univ.val.map f + Finset.univ.val.map g := by
      intro α β _ _ f g
      rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
        Multiset.map_map, Multiset.map_map]
      rfl
    rw [split, split, Multiset.map_const', Multiset.map_const', Multiset.map_const',
      Finset.card_val, Finset.card_val, Finset.card_val, Finset.card_univ, Finset.card_univ,
      Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, cq, cn, Nat.card_unique, Multiset.replicate_one,
      Multiset.singleton_add]

lemma fewest (n m d : ℕ) (hn : 0 < n) (hm : m ∣ n) (hmm : m * m ≤ n)
    (hmax : ∀ x, x ∣ n → x * x ≤ n → x ≤ m) (hd : d ∣ n) :
    n / m + m ≤ n / d + d ∧ (n / d + d = n / m + m ↔ d = m ∨ d = n / m) := by
  have small : ∀ x, x ∣ n → x * x ≤ n → n / m + m ≤ n / x + x ∧ (n / x + x = n / m + m ↔ x = m) := by
    intro x hx hxx
    have hxm := hmax x hx hxx
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hn
    have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm hn
    obtain ⟨e, he⟩ := hx
    obtain ⟨f, hf⟩ := hm
    have e1 : n / x = e := by rw [he]; exact Nat.mul_div_cancel_left _ hx0
    have f1 : n / m = f := by rw [hf]; exact Nat.mul_div_cancel_left _ hm0
    have hmf : m ≤ f := by
      rw [hf] at hmm
      exact Nat.le_of_mul_le_mul_left hmm hm0
    rw [e1, f1]
    have key : (x : ℤ) * ((e + x) - (f + m)) = (m - x) * (f - x) := by
      have : (x : ℤ) * e = m * f := by exact_mod_cast (he.symm.trans hf)
      linear_combination this
    have h1 : (0 : ℤ) ≤ m - x := by omega
    have h2 : (0 : ℤ) ≤ f - x := by omega
    have hx' : (0 : ℤ) < x := by omega
    have hle : (0 : ℤ) ≤ (e + x) - (f + m) :=
      nonneg_of_mul_nonneg_right (key ▸ mul_nonneg h1 h2) hx'
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have z : (e : ℤ) + x - (f + m) = 0 := by omega
      rw [z, mul_zero] at key
      rcases mul_eq_zero.mp key.symm with h' | h'
      · omega
      · omega
    · subst h
      have : e = f := Nat.eq_of_mul_eq_mul_left hx0 (he.symm.trans hf)
      omega
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
  have hdd : n / (n / d) = d := Nat.div_div_self hd hn.ne'
  by_cases h : d * d ≤ n
  · obtain ⟨a, b⟩ := small d hd h
    refine ⟨a, b.trans ⟨Or.inl, ?_⟩⟩
    rintro (h' | h')
    · exact h'
    · have hfm : n / m ∣ n := Nat.div_dvd_of_dvd hm
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hm hn
      have hmf : m ≤ n / m := (Nat.le_div_iff_mul_le hm0).mpr hmm
      have : d ≤ m := hmax d hd h
      omega
  · have hd' : n / d ∣ n := Nat.div_dvd_of_dvd hd
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
    have hlt : n / d < d := by
      by_contra hc
      push Not at hc
      exact h (le_trans (Nat.mul_le_mul_left d hc) hmul.le)
    have hsq : (n / d) * (n / d) ≤ n :=
      le_trans (Nat.mul_le_mul_right _ hlt.le) hmul.le
    obtain ⟨a, b⟩ := small (n / d) hd' hsq
    rw [hdd, add_comm d] at a b
    refine ⟨a, b.trans ⟨fun h' => Or.inr (by rw [← h', hdd]), ?_⟩⟩
    rintro (h' | h')
    · exact absurd hmm (h' ▸ h)
    · rw [h', Nat.div_div_self hm hn.ne']

def d5Map : DihedralGroup 5 → Perm (ZMod 5)
  | .r i => aff 1 i
  | .sr i => aff (-1) (-i)

/-- x.grp.zoo.small-nonabelian-semidirect-products.15.solution -/
theorem solution15 :
    -- (a) the table and the names
    (Nat.card (ConjClasses (GU (Ud 5 1))) = 5 ∧ Nat.card (ConjClasses (GU (Ud 5 2))) = 4 ∧
     Nat.card (ConjClasses (GU (Ud 5 4))) = 5 ∧ Nat.card (ConjClasses (GU (Ud 7 2))) = 5 ∧
     Nat.card (ConjClasses (GU (Ud 7 3))) = 5 ∧ Nat.card (ConjClasses (GU (Ud 7 6))) = 7) ∧
    (Nonempty (GU (Ud 5 1) ≃* Cy 5) ∧ Nonempty (DihedralGroup 5 ≃* GU (Ud 5 2)) ∧
     Ud 5 4 = ⊤ ∧ GU (Ud 7 3) = C73) ∧
    -- (b), (c)
    (∀ (p : ℕ) [Fact p.Prime] (d : ℕ), d ∣ p - 1 →
      Nat.card (GU (Ud p d)) = p * d ∧
      Nat.card (ConjClasses (GU (Ud p d))) = (p - 1) / d + d ∧
      ∀ [Fintype (ConjClasses (GU (Ud p d)))],
        (Finset.univ.val.map (fun C : ConjClasses (GU (Ud p d)) => Nat.card C.carrier))
          = 1 ::ₘ (Multiset.replicate ((p - 1) / d) d + Multiset.replicate (d - 1) p)) ∧
    -- (d)
    (∀ (p : ℕ) [Fact p.Prime] (m : ℕ), m ∣ p - 1 → m * m ≤ p - 1 →
      (∀ x, x ∣ p - 1 → x * x ≤ p - 1 → x ≤ m) → ∀ d, d ∣ p - 1 →
        Nat.card (ConjClasses (GU (Ud p m))) ≤ Nat.card (ConjClasses (GU (Ud p d))) ∧
        (Nat.card (ConjClasses (GU (Ud p d))) = Nat.card (ConjClasses (GU (Ud p m)))
          ↔ d = m ∨ d = (p - 1) / m)) ∧
    (∀ d ∈ Nat.divisors 4, 4 / 2 + 2 ≤ 4 / d + d ∧ (4 / d + d = 4 ↔ d = 2)) ∧
    (∀ d ∈ Nat.divisors 6, 5 ≤ 6 / d + d ∧ (6 / d + d = 5 ↔ d = 2 ∨ d = 3)) ∧
    (∀ d ∈ Nat.divisors 12, 7 ≤ 12 / d + d ∧ (12 / d + d = 7 ↔ d = 3 ∨ d = 4)) := by
  have cnt : ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), d ∣ p - 1 →
      Nat.card (ConjClasses (GU (Ud p d))) = (p - 1) / d + d :=
    fun p _ d h => (classes p (Ud p d) d (card_Ud p d h)).1
  have ord : ∀ (p : ℕ) [Fact p.Prime] (d : ℕ), d ∣ p - 1 → Nat.card (GU (Ud p d)) = p * d := by
    intro p _ d h
    rw [card_GU, card_Ud p d h, mul_comm]
  have h51 : Nonempty (GU (Ud 5 1) ≃* Cy 5) := by
    have : IsCyclic (GU (Ud 5 1)) := isCyclic_of_prime_card (p := 5) (by rw [ord 5 1 (by norm_num)])
    refine ⟨mulEquivOfCyclicCardEq ?_⟩
    rw [ord 5 1 (by norm_num)]
    exact (Nat.card_zmod 5).symm
  have h52 : Nonempty (DihedralGroup 5 ≃* GU (Ud 5 2)) := by
    have hm : ∀ x y, d5Map (x * y) = d5Map x * d5Map y := by decide +kernel
    have hi : Function.Injective d5Map := by
      unfold Function.Injective; decide +kernel
    have hmem : ∀ x, d5Map x ∈ GU (Ud 5 2) := by
      rintro (i | i)
      · exact ⟨1, one_mem _, i, rfl⟩
      · exact ⟨-1, (mem_Ud _).mpr (by decide), -i, rfl⟩
    let F : DihedralGroup 5 →* GU (Ud 5 2) :=
      MonoidHom.mk' (fun x => ⟨d5Map x, hmem x⟩) (fun x y => Subtype.ext (hm x y))
    have hFi : Function.Injective F := fun x y h => hi (congrArg Subtype.val h)
    refine ⟨MulEquiv.ofBijective F ((Nat.bijective_iff_injective_and_card F).mpr ⟨hFi, ?_⟩)⟩
    rw [ord 5 2 (by norm_num), DihedralGroup.nat_card]
  have h54 : Ud 5 4 = ⊤ := by
    rw [eq_top_iff]
    intro c _
    exact (mem_Ud _).mpr (ZMod.units_pow_card_sub_one_eq_one 5 c)
  have h73 : GU (Ud 7 3) = C73 := C73_eq.symm
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨h51, h52, h54, h73⟩, ?_, ?_, by decide, by decide, by decide⟩
  · rw [cnt 5 1 (by norm_num)]
  · rw [cnt 5 2 (by norm_num)]
  · rw [cnt 5 4 (by norm_num)]
  · rw [cnt 7 2 (by norm_num)]
  · rw [cnt 7 3 (by norm_num)]
  · rw [cnt 7 6 (by norm_num)]
  · intro p _ d h
    exact ⟨ord p d h, (classes p _ d (card_Ud p d h))⟩
  · intro p hp m hm hmm hmax d hd
    have hpos : 0 < p - 1 := by
      have := hp.out.two_le
      omega
    rw [cnt p d hd, cnt p m hm]
    exact fewest (p - 1) m d hpos hm hmm hmax hd

end Arche.Lessons.Sol.L8.B30
