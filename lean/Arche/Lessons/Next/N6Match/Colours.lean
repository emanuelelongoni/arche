import Arche.Lessons.Cosets.ProductFormulaOrbit

/-!
# How many matching pairs?

`colours` certifies `x.cat.match.colours.solution`.
-/

namespace Arche.Lessons.Next.N6Match.Colours

open scoped Pointwise

universe u v w

/-- The set of the pairs `(x, y)` with `f x = g y`. -/
abbrev Pairs {X : Type u} {Y : Type v} {Z : Type w} (f : X → Z) (g : Y → Z) : Type (max u v) :=
  {p : X × Y // f p.1 = g p.2}

/-- The cited count, `cat.match.fibres` (c): a matching pair is a point `z` with an element of the fibre
of `f` and an element of the fibre of `g` over `z`. -/
theorem card_pairs {X : Type u} {Y : Type v} {Z : Type w} [Finite X] [Finite Y] [Fintype Z]
    (f : X → Z) (g : Y → Z) :
    Nat.card (Pairs f g) = ∑ z, Nat.card {x // f x = z} * Nat.card {y // g y = z} := by
  have e : Pairs f g ≃ Σ z, {x // f x = z} × {y // g y = z} :=
    { toFun := fun p => ⟨f p.1.1, ⟨p.1.1, rfl⟩, ⟨p.1.2, p.2.symm⟩⟩
      invFun := fun q => ⟨(q.2.1.1, q.2.2.1), q.2.1.2.trans q.2.2.2.symm⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨z, ⟨x, rfl⟩, ⟨y, hy⟩⟩; rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  exact Finset.sum_congr rfl fun z _ => Nat.card_prod _ _

/-! ## Step 1: two bags. The colour `true` is red and `false` is blue. -/

theorem two_bags {X : Type u} {Y : Type v} [Finite X] [Finite Y] (f : X → Bool) (g : Y → Bool)
    (fr : Nat.card {x // f x = true} = 2) (fb : Nat.card {x // f x = false} = 3)
    (gr : Nat.card {y // g y = true} = 4) (gb : Nat.card {y // g y = false} = 1) :
    Nat.card (Pairs f g) = 11 := by
  rw [card_pairs, Fintype.sum_bool, fr, fb, gr, gb]

/-- If both colours are equally frequent in the first bag, half of all pairs match. -/
theorem half {X : Type u} {Y : Type v} [Finite X] [Finite Y] (f : X → Bool) (g : Y → Bool)
    (h : Nat.card {x // f x = true} = Nat.card {x // f x = false}) :
    (Nat.card (Pairs f g) : ℚ) = Nat.card X * Nat.card Y / 2 := by
  have hX : Nat.card X = ∑ z, Nat.card {x // f x = z} := by
    rw [← Nat.card_sigma]; exact (Nat.card_congr (Equiv.sigmaFiberEquiv f)).symm
  have hY : Nat.card Y = ∑ z, Nat.card {y // g y = z} := by
    rw [← Nat.card_sigma]; exact (Nat.card_congr (Equiv.sigmaFiberEquiv g)).symm
  rw [card_pairs, hX, hY]
  simp only [Fintype.sum_bool, h]
  push_cast
  ring

/-- The same if both colours are equally frequent in the second bag. -/
theorem half' {X : Type u} {Y : Type v} [Finite X] [Finite Y] (f : X → Bool) (g : Y → Bool)
    (h : Nat.card {y // g y = true} = Nat.card {y // g y = false}) :
    (Nat.card (Pairs f g) : ℚ) = Nat.card X * Nat.card Y / 2 := by
  have swap : Nat.card (Pairs f g) = Nat.card (Pairs g f) :=
    Nat.card_congr ((Equiv.prodComm X Y).subtypeEquiv fun _ => eq_comm)
  rw [swap, half g f h, mul_comm]

/-! ## Step 2: groups -/

section Groups

variable {G : Type u} {H : Type v} {K : Type w} [Group G] [Group H] [Group K]

/-- The fibre over a point of the image is a coset of the kernel. -/
theorem fibre_eq_coset (f : G →* K) (x₀ : G) : {x | f x = f x₀} = x₀ • (f.ker : Set G) := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe, MonoidHom.mem_ker, map_mul,
    map_inv, inv_mul_eq_one, Set.mem_ofPred_eq, eq_comm]

theorem card_fibre [Finite G] (f : G →* K) {z : K} (hz : z ∈ f.range) :
    (Nat.card {x // f x = z} : ℚ) = Nat.card G / Nat.card f.range := by
  obtain ⟨x₀, rfl⟩ := hz
  have : Finite f.range := inferInstanceAs (Finite (Set.range f))
  have fibre : Nat.card {x // f x = f x₀} = Nat.card f.ker := by
    change Nat.card ({x | f x = f x₀} : Set G) = _
    rw [fibre_eq_coset]
    exact Nat.card_congr (Subgroup.leftCosetEquivSubgroup x₀)
  have total : Nat.card G = Nat.card f.range * Nat.card f.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  have : (Nat.card f.range : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [fibre, eq_div_iff this, total]
  push_cast
  ring

theorem card_fibre_outside (f : G →* K) {z : K} (hz : z ∉ f.range) :
    Nat.card {x // f x = z} = 0 := by
  have : IsEmpty {x // f x = z} := ⟨fun x => hz ⟨x.1, x.2⟩⟩
  exact Nat.card_of_isEmpty

variable [Finite G] [Finite H] [Finite K] (f : G →* K) (g : H →* K)

/-- `|P| = |A ∩ B| · |G| / |A| · |H| / |B|`, where `A` and `B` are the images. -/
theorem card_pairs_group :
    (Nat.card (Pairs f g) : ℚ) = Nat.card (f.range ⊓ g.range : Subgroup K) *
      (Nat.card G / Nat.card f.range) * (Nat.card H / Nat.card g.range) := by
  classical
  have : Fintype K := Fintype.ofFinite K
  rw [card_pairs]
  push_cast
  have each : ∀ z : K, (Nat.card {x // f x = z} : ℚ) * Nat.card {y // g y = z} =
      if z ∈ f.range ⊓ g.range then
        (Nat.card G / Nat.card f.range : ℚ) * (Nat.card H / Nat.card g.range) else 0 := by
    intro z
    split_ifs with h
    · rw [card_fibre f h.1, card_fibre g h.2]
    · by_cases hf : z ∈ f.range
      · rw [card_fibre_outside g fun hg => h ⟨hf, hg⟩, Nat.cast_zero, mul_zero]
      · rw [card_fibre_outside f hf, Nat.cast_zero, zero_mul]
  rw [Finset.sum_congr rfl fun z _ => each z, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, mul_assoc]

/-- `|P| = |G| |H| / |f(G) g(H)|`. -/
theorem card_pairs_eq :
    (Nat.card (Pairs f g) : ℚ) =
      Nat.card G * Nat.card H / Nat.card ↥(Set.range f * Set.range g : Set K) := by
  have formula := Cosets.ProductFormulaOrbit.productCard f.range g.range
  rw [MonoidHom.coe_range, MonoidHom.coe_range] at formula
  have formula' : (Nat.card ↥(Set.range f * Set.range g : Set K) : ℚ) *
      Nat.card (f.range ⊓ g.range : Subgroup K) = Nat.card f.range * Nat.card g.range := by
    exact_mod_cast formula
  have hA : (Nat.card f.range : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hB : (Nat.card g.range : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hAB : (Nat.card ↥(Set.range f * Set.range g : Set K) : ℚ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at formula'
    exact mul_ne_zero hA hB formula'.symm
  rw [card_pairs_group, eq_div_iff hAB]
  field_simp
  linear_combination (Nat.card G * Nat.card H : ℚ) * formula'

/-! ## Step 3: surjective homomorphisms -/

omit [Finite G] [Finite H] [Finite K] in
/-- If `f` or `g` is surjective, then `f(G) g(H) = K`. -/
theorem range_mul_range (h : Function.Surjective f ∨ Function.Surjective g) :
    (Set.range f * Set.range g : Set K) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  rcases h with h | h
  · obtain ⟨x, hx⟩ := h z
    exact ⟨z, ⟨x, hx⟩, 1, ⟨1, map_one g⟩, mul_one z⟩
  · obtain ⟨y, hy⟩ := h z
    exact ⟨1, ⟨1, map_one f⟩, z, ⟨y, hy⟩, one_mul z⟩

theorem card_pairs_surjective (h : Function.Surjective f ∨ Function.Surjective g) :
    (Nat.card (Pairs f g) : ℚ) = Nat.card G * Nat.card H / Nat.card K := by
  rw [card_pairs_eq, range_mul_range f g h, Nat.card_congr (Equiv.Set.univ K)]

end Groups

/-- The group with two elements. -/
abbrev C₂ : Type := Multiplicative (ZMod 2)

/-- Two trivial groups over a group with two elements. -/
theorem trivial_groups :
    ¬ Function.Surjective (1 : Unit →* C₂) ∧ Nat.card C₂ = 2 ∧
      Nat.card (Pairs (1 : Unit →* C₂) (1 : Unit →* C₂)) = 1 ∧
      (Nat.card Unit * Nat.card Unit / Nat.card C₂ : ℚ) = 1 / 2 := by
  have two : Nat.card C₂ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨by decide, two, ?_, by rw [two]; simp⟩
  rw [Nat.card_eq_fintype_card]
  decide

/-- The two factors of `C₂ × C₂`. -/
theorem two_factors :
    ¬ Function.Surjective (MonoidHom.inl C₂ C₂) ∧ ¬ Function.Surjective (MonoidHom.inr C₂ C₂) ∧
      Nat.card (Pairs (MonoidHom.inl C₂ C₂) (MonoidHom.inr C₂ C₂)) = 1 ∧
      (Nat.card C₂ * Nat.card C₂ / Nat.card (C₂ × C₂) : ℚ) = 1 := by
  have two : Nat.card C₂ = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨by decide, by decide, ?_, by rw [Nat.card_prod, two]; norm_num⟩
  rw [Nat.card_eq_fintype_card]
  decide

/-- `x.cat.match.colours.solution`: (a) the two bags give `11` pairs, whereas `5 · 5 / 2` is not an
integer, and is right if in one of the bags both colours are equally frequent; (b) the
number of matching pairs for two homomorphisms of finite groups; (c) the case where one of
them is surjective, and two examples where neither is: in one the formula fails, in the other it holds. -/
theorem colours :
    (∀ (X : Type u) (Y : Type v) [Finite X] [Finite Y] (f : X → Bool) (g : Y → Bool),
      (Nat.card {x // f x = true} = 2 → Nat.card {x // f x = false} = 3 →
        Nat.card {y // g y = true} = 4 → Nat.card {y // g y = false} = 1 →
        Nat.card (Pairs f g) = 11) ∧
      ((Nat.card {x // f x = true} = Nat.card {x // f x = false} ∨
          Nat.card {y // g y = true} = Nat.card {y // g y = false}) →
        (Nat.card (Pairs f g) : ℚ) = Nat.card X * Nat.card Y / 2)) ∧
    (¬ ∃ n : ℤ, (n : ℚ) = 5 * 5 / 2) ∧
    (∀ (G : Type u) (H : Type v) (K : Type w) [Group G] [Group H] [Group K]
      [Finite G] [Finite H] [Finite K] (f : G →* K) (g : H →* K),
      (Nat.card (Pairs f g) : ℚ) =
        Nat.card G * Nat.card H / Nat.card ↥(Set.range f * Set.range g : Set K) ∧
      ((Function.Surjective f ∨ Function.Surjective g) →
        (Nat.card (Pairs f g) : ℚ) = Nat.card G * Nat.card H / Nat.card K)) ∧
    (¬ Function.Surjective (1 : Unit →* C₂) ∧ Nat.card C₂ = 2 ∧
      Nat.card (Pairs (1 : Unit →* C₂) (1 : Unit →* C₂)) = 1 ∧
      (Nat.card Unit * Nat.card Unit / Nat.card C₂ : ℚ) = 1 / 2) ∧
    (¬ Function.Surjective (MonoidHom.inl C₂ C₂) ∧ ¬ Function.Surjective (MonoidHom.inr C₂ C₂) ∧
      Nat.card (Pairs (MonoidHom.inl C₂ C₂) (MonoidHom.inr C₂ C₂)) = 1 ∧
      (Nat.card C₂ * Nat.card C₂ / Nat.card (C₂ × C₂) : ℚ) = 1) := by
  refine ⟨fun X Y _ _ f g => ⟨two_bags f g, fun h => h.elim (half f g) (half' f g)⟩, ?_,
    fun G H K _ _ _ _ _ _ f g => ⟨card_pairs_eq f g, card_pairs_surjective f g⟩,
    trivial_groups, two_factors⟩
  rintro ⟨n, hn⟩
  have : (2 * n : ℚ) = 25 := by rw [hn]; norm_num
  have : 2 * n = 25 := by exact_mod_cast this
  omega

end Arche.Lessons.Next.N6Match.Colours
