import Arche.Lessons.Sol.L8.B10

/-!
Solutions of exercises 12 to 16 of the lesson on the alternating group `A₄`, and of exercises 1 to 3
of the lesson on cyclic groups and the integers. The points 1, 2, 3, 4 are `0, 1, 2, 3` in `Fin 4`;
products apply the right factor first. The group `A₄`, its elements and subgroups and their
classification are those of `Arche.Lessons.Sol.L8.B10`.
-/

set_option maxRecDepth 10000

namespace Arche.Lessons.Sol.L8.B11

open Equiv Arche.Lessons.Sol.L8.B10

/-! ### Exercise 12 -/

lemma class_image {K : Type*} [Group K] (φ : MulAut K) (k : K) :
    φ '' {h | IsConj k h} = {h | IsConj (φ k) h} := by
  ext h
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact φ.toMonoidHom.map_isConj hx
  · intro hh
    refine ⟨φ.symm h, ?_, φ.apply_symm_apply h⟩
    have := φ.symm.toMonoidHom.map_isConj hh
    simpa using this

/-- `x.grp.zoo.alternating-group-a4.12.solution` -/
theorem sol12 :
    (∀ (φ : MulAut G) (k : G), φ '' {h | IsConj k h} = {h | IsConj (φ k) h}) ∧
    (¬ ∀ (φ : MulAut G) (k : G), φ '' {h | IsConj k h} = {h | IsConj k h}) ∧
    (∃ φ : MulAut G,
      (∀ x : G, (φ x : Perm (Fin 4)) = swap 0 1 * x.1 * (swap 0 1)⁻¹) ∧
      φ (c3 0 1 2) = c3 0 2 1 ∧
      φ '' {h | IsConj (c3 0 1 2) h} ≠ {h | IsConj (c3 0 1 2) h} ∧
      (¬ ∃ g : G, ∀ x : G, φ x = g * x * g⁻¹)) ∧
    ((Finset.univ.image fun g : G => g * c3 0 1 2 * g⁻¹) =
        {c3 0 1 2, c3 0 3 1, c3 0 2 3, c3 1 3 2} ∧
      (Finset.univ.image fun g : G => g * c3 0 1 2 * g⁻¹).card = 4 ∧
      a * c3 0 1 2 * a⁻¹ = c3 0 3 1 ∧ b * c3 0 1 2 * b⁻¹ = c3 0 2 3 ∧
      c * c3 0 1 2 * c⁻¹ = c3 1 3 2 ∧ ¬ IsConj (c3 0 1 2) (c3 0 2 1)) := by
  have nc : ∀ g : G, g * c3 0 1 2 * g⁻¹ ≠ c3 0 2 1 := by decide +kernel
  have notconj : ¬ IsConj (c3 0 1 2) (c3 0 2 1) := by
    rw [isConj_iff]
    rintro ⟨g, hg⟩
    exact nc g hg
  let φ : MulAut G := MulAut.conjNormal (swap 0 1 : Perm (Fin 4))
  have hφ : ∀ x : G, (φ x : Perm (Fin 4)) = swap 0 1 * x.1 * (swap 0 1)⁻¹ := fun x =>
    MulAut.conjNormal_apply _ x
  have h1 : φ (c3 0 1 2) = c3 0 2 1 := by
    apply Subtype.ext
    rw [hφ]
    decide +kernel
  have h2 : φ '' {h | IsConj (c3 0 1 2) h} ≠ {h | IsConj (c3 0 1 2) h} := by
    intro e
    have : c3 0 2 1 ∈ φ '' {h | IsConj (c3 0 1 2) h} :=
      ⟨c3 0 1 2, IsConj.refl _, h1⟩
    rw [e] at this
    exact notconj this
  refine ⟨class_image, fun h => h2 (h φ _), ⟨φ, hφ, h1, h2, ?_⟩, ?_, ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, notconj⟩
  · rintro ⟨g, hg⟩
    exact nc g ((hg _).symm.trans h1)
  · decide +kernel
  · decide +kernel

/-! ### Exercise 13 -/

/-- Homomorphisms out of `A₄` to a group in which all of them kill `V` are the elements of order
dividing 3. -/
lemma card_homs (H : Type*) [Group H] (hk : ∀ f : G →* H, V ≤ f.ker) :
    Nat.card (G →* H) = Nat.card {h : H // h ^ 3 = 1} := by
  have : V.Normal := V_normal
  have cq : Nat.card (G ⧸ V) = 3 := by
    have h := V.card_mul_index
    rw [card_V, cardG] at h
    change V.index = 3
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have x3 : (c3 0 1 2 : G) ^ 3 = 1 := by decide +kernel
  have xV : (c3 0 1 2 : G) ∉ V := by
    rw [mem_V]; decide +kernel
  set g : G ⧸ V := QuotientGroup.mk (c3 0 1 2) with hg
  have g1 : g ≠ 1 := fun e => xV ((QuotientGroup.eq_one_iff _).mp e)
  have gen : ∀ y : G ⧸ V, y ∈ Subgroup.zpowers g := fun y => mem_zpowers_of_prime_card cq g1
  have og : orderOf g = 3 := by
    refine orderOf_eq_prime ?_ g1
    rw [hg, ← QuotientGroup.mk_pow, x3, QuotientGroup.mk_one]
  have val : ∀ f : G →* H, (f (c3 0 1 2)) ^ 3 = 1 := fun f => by
    rw [← map_pow, x3, map_one]
  refine Nat.card_eq_of_bijective (fun f => ⟨f (c3 0 1 2), val f⟩) ⟨?_, ?_⟩
  · intro f f' e
    have e' : f (c3 0 1 2) = f' (c3 0 1 2) := congrArg Subtype.val e
    have : QuotientGroup.lift V f (hk f) = QuotientGroup.lift V f' (hk f') := by
      refine MonoidHom.ext fun y => ?_
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (gen y)
      rw [map_zpow, map_zpow, hg, QuotientGroup.lift_mk, QuotientGroup.lift_mk, e']
    refine MonoidHom.ext fun x => ?_
    have := DFunLike.congr_fun this (QuotientGroup.mk x)
    simpa using this
  · rintro ⟨h, h3⟩
    have d : orderOf h ∣ orderOf g := og ▸ orderOf_dvd_of_pow_eq_one h3
    refine ⟨(monoidHomOfForallMemZpowers gen d).comp (QuotientGroup.mk' V), Subtype.ext ?_⟩
    change monoidHomOfForallMemZpowers gen d g = h
    exact monoidHomOfForallMemZpowers_apply_gen gen d

lemma comm_kills {H : Type*} [CommGroup H] (f : G →* H) : V ≤ f.ker :=
  D_eq ▸ Group.Abelianization.commutator_le_ker f

/-- `x.grp.zoo.alternating-group-a4.13.solution` -/
theorem sol13 :
    (∀ (H : Type) [Group H] (f : G →* H), f.ker = ⊥ ∨ f.ker = V ∨ f.ker = ⊤) ∧
    Nat.card (G →* Multiplicative (ZMod 6)) = 3 ∧
    Nat.card (G →* Perm (Fin 3)) = 3 ∧
    Nat.card (G →* Multiplicative (ZMod 2)) = 1 ∧
    (Nat.card {f : G →* Perm (Fin 3) // f.ker = ⊥} = 0 ∧
      Nat.card {f : G →* Perm (Fin 3) // f.ker = ⊤} = 1 ∧
      Nat.card {f : G →* Perm (Fin 3) // f.ker = V} = 2 ∧
      (∀ f : G →* Perm (Fin 3), f.ker = V → f.range = alternatingGroup (Fin 3))) := by
  have ker : ∀ (H : Type) [Group H] (f : G →* H), f.ker = ⊥ ∨ f.ker = V ∨ f.ker = ⊤ :=
    fun H _ f => (normal_iff _).mp inferInstance
  have c6 : Nat.card (Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]; decide
  have noinj : ∀ f : G →* Perm (Fin 3), f.ker ≠ ⊥ := by
    intro f e
    have := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp e)
    rw [cardG, c6] at this
    omega
  have kills : ∀ f : G →* Perm (Fin 3), V ≤ f.ker := by
    intro f
    rcases ker _ f with h | h | h
    · exact absurd h (noinj f)
    · exact h.ge
    · rw [h]; exact le_top
  have s3 : Nat.card (G →* Perm (Fin 3)) = 3 := by
    rw [card_homs _ kills, Nat.card_eq_fintype_card]; decide
  have top1 : Nat.card {f : G →* Perm (Fin 3) // f.ker = ⊤} = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun f f' => Subtype.ext ?_⟩,
      ⟨⟨1, MonoidHom.ker_one⟩⟩⟩
    rw [MonoidHom.ker_eq_top_iff.mp f.2, MonoidHom.ker_eq_top_iff.mp f'.2]
  have range : ∀ f : G →* Perm (Fin 3), f.ker = V → f.range = alternatingGroup (Fin 3) := by
    intro f hf
    have r3 : Nat.card f.range = 3 := by
      rw [← Subgroup.index_ker, hf]
      have h := V.card_mul_index
      rw [card_V, cardG] at h
      omega
    refine Perm.eq_alternatingGroup_of_index_eq_two ?_
    have h := f.range.card_mul_index
    rw [r3, c6] at h
    omega
  refine ⟨ker, ?_, s3, ?_, ?_, top1, ?_, range⟩
  · rw [card_homs _ fun f => comm_kills f, Nat.card_eq_fintype_card]; decide
  · rw [card_homs _ fun f => comm_kills f, Nat.card_eq_fintype_card]; decide
  · have : IsEmpty {f : G →* Perm (Fin 3) // f.ker = ⊥} := ⟨fun f => noinj f.1 f.2⟩
    exact Nat.card_of_isEmpty
  · classical
    have : Finite (G →* Perm (Fin 3)) := Finite.of_injective (fun f => ⇑f) DFunLike.coe_injective
    have split : {f : G →* Perm (Fin 3) // ¬ f.ker = ⊤} ≃ {f : G →* Perm (Fin 3) // f.ker = V} :=
      Equiv.subtypeEquivRight fun f => by
        constructor
        · intro h
          rcases ker _ f with h' | h' | h'
          exacts [absurd h' (noinj f), h', absurd h' h]
        · intro h e
          exact V_ne_top (h.symm.trans e)
    have := Nat.card_congr (Equiv.sumCompl fun f : G →* Perm (Fin 3) => f.ker = ⊤)
    rw [Nat.card_sum, Nat.card_congr split, top1, s3] at this
    omega

/-! ### Exercise 14 -/

open MulAction in
lemma card_eq_index {X : Type*} [MulAction G X] [IsPretransitive G X] (x : X) :
    Nat.card X = (stabilizer G x).index :=
  (index_stabilizer_of_transitive G x).symm

lemma index_cases (H : Subgroup G) :
    (H = ⊥ ∧ H.index = 12) ∨ ((H = Aa ∨ H = B10.Ab ∨ H = Ac) ∧ H.index = 6) ∨
    ((∃ i, H = P i) ∧ H.index = 4) ∨ (H = V ∧ H.index = 3) ∨ (H = ⊤ ∧ H.index = 1) := by
  have h := H.card_mul_index
  rw [cardG] at h
  rcases classify H with e | e | e | e | ⟨i, e⟩ | e | e
  · rw [e, Subgroup.card_bot] at h
    exact Or.inl ⟨e, by rw [e]; omega⟩
  · rw [e, card_Aa] at h
    exact Or.inr (Or.inl ⟨Or.inl e, by rw [e]; omega⟩)
  · rw [e, card_Ab] at h
    exact Or.inr (Or.inl ⟨Or.inr (Or.inl e), by rw [e]; omega⟩)
  · rw [e, card_Ac] at h
    exact Or.inr (Or.inl ⟨Or.inr (Or.inr e), by rw [e]; omega⟩)
  · rw [e, card_P] at h
    exact Or.inr (Or.inr (Or.inl ⟨⟨i, e⟩, by rw [e]; omega⟩))
  · rw [e, card_V] at h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e, by rw [e]; omega⟩)))
  · rw [e, card_top] at h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e, by rw [e]; omega⟩)))

lemma conj_of_index_eq (H K : Subgroup G) (h : H.index = K.index) :
    ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K := by
  have hc : Nat.card H = Nat.card K := by
    have h1 := H.card_mul_index
    have h2 := K.card_mul_index
    have : K.index ≠ 0 := Subgroup.index_ne_zero_of_finite
    rw [h] at h1
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero this) (h1.trans h2.symm)
  have cj : ∀ (H : Subgroup G) (g : G), Nat.card (H.map (MulAut.conj g).toMonoidHom) = Nat.card H :=
    fun H g => Subgroup.card_map_of_injective (MulAut.conj g).injective
  have reps : ∀ K ∈ ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)),
      ∀ L ∈ ({⊥, Aa, P 3, V, ⊤} : Set (Subgroup G)), Nat.card K = Nat.card L → K = L := by
    intro K hK L hL h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hK hL
    rcases hK with rfl | rfl | rfl | rfl | rfl <;> rcases hL with rfl | rfl | rfl | rfl | rfl <;>
      first
      | rfl
      | (simp only [Subgroup.card_bot, card_Aa, card_P, card_V, card_top] at h; omega)
  have ex := sol11.{0}.2.2.2.2.1
  obtain ⟨R, ⟨hR, g1, h1⟩, -⟩ := ex H
  obtain ⟨S, ⟨hS, g2, h2⟩, -⟩ := ex K
  have : R = S := reps R hR S hS (by rw [← cj R g1, ← cj S g2, h1, h2, hc])
  subst this
  refine ⟨g2 * g1⁻¹, ?_⟩
  rw [← h1, ← h2, Subgroup.map_map]
  congr 1
  ext x
  simp [mul_assoc]

open MulAction in
lemma unique_action (X Y : Type*) [MulAction G X] [IsPretransitive G X] [Nonempty X]
    [MulAction G Y] [IsPretransitive G Y] [Nonempty Y] (h : Nat.card X = Nat.card Y) :
    ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y⟩ := ‹Nonempty Y›
  rw [card_eq_index x, card_eq_index y] at h
  obtain ⟨g, hg⟩ := conj_of_index_eq _ _ h
  set x' := g • x with hx'
  have st : stabilizer G x' = stabilizer G y := by
    rw [hx', stabilizer_smul_eq_stabilizer_map_conj]
    exact hg
  have key : ∀ k l : G, k • x' = l • x' ↔ k • y = l • y := by
    intro k l
    have m : ∀ (Z : Type _) [MulAction G Z] (z : Z), k • z = l • z ↔ k⁻¹ * l ∈ stabilizer G z := by
      intro Z _ z
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
    have m' : ∀ (Z : Type _) [MulAction G Z] (z : Z), k • z = l • z ↔ k⁻¹ * l ∈ stabilizer G z := by
      intro Z _ z
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]
    exact (m X x').trans (st ▸ (m' Y y).symm)
  choose s hs using fun w : X => exists_smul_eq G x' w
  choose r hr using fun w : Y => exists_smul_eq G y w
  refine ⟨⟨fun w => s w • y, fun w => r w • x', fun w => ?_, fun w => ?_⟩, fun k w => ?_⟩
  · have : r (s w • y) • y = s w • y := hr _
    exact ((key _ _).mpr this).trans (hs w)
  · have : s (r w • x') • x' = r w • x' := hs _
    exact ((key _ _).mp this).trans (hr w)
  · change s (k • w) • y = k • s w • y
    rw [← mul_smul]
    apply (key _ _).mp
    rw [mul_smul, hs, hs]

universe u v in
open MulAction in
/-- `x.grp.zoo.alternating-group-a4.14.solution` -/
theorem sol14 :
    (∀ (X : Type u) [MulAction G X] [IsPretransitive G X] [Nonempty X],
      Nat.card X ∈ ({1, 3, 4, 6, 12} : Finset ℕ)) ∧
    (∀ n ∈ ({1, 3, 4, 6, 12} : Finset ℕ), ∃ (X : Type) (_ : MulAction G X),
      IsPretransitive G X ∧ Nonempty X ∧ Nat.card X = n) ∧
    (∀ (X : Type u) (Y : Type v) [MulAction G X] [IsPretransitive G X] [Nonempty X]
      [MulAction G Y] [IsPretransitive G Y] [Nonempty Y], Nat.card X = Nat.card Y →
      ∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x) ∧
    (∀ (X : Type u) [MulAction G X] [IsPretransitive G X] [Nonempty X], Nat.card X ≠ 2) ∧
    ((∀ i j : Fin 4, ∃ g : G, g.1 i = j) ∧ (∀ (g : G) (i : Fin 4), g.1 i = i ↔ g ∈ P i)) ∧
    (∀ (X : Type u) [MulAction G X] [IsPretransitive G X] [Nonempty X], Nat.card X = 3 →
      ∀ v ∈ V, ∀ x : X, v • x = x) ∧
    (∀ (X : Type u) [MulAction G X] [IsPretransitive G X] [Nonempty X], Nat.card X = 12 →
      ∀ x : X, Function.Bijective fun g : G => g • x) ∧
    ((∀ g : G, ∀ u ∈ ({a, b, c} : Finset G), g * u * g⁻¹ ∈ ({a, b, c} : Finset G)) ∧
      (∀ u ∈ ({a, b, c} : Finset G), ∀ w ∈ ({a, b, c} : Finset G), ∃ g : G, g * u * g⁻¹ = w) ∧
      (∀ v ∈ V, ∀ u ∈ ({a, b, c} : Finset G), v * u * v⁻¹ = u) ∧
      ({a, b, c} : Finset G).card = 3) := by
  have onThree : (∀ g : G, ∀ u ∈ ({a, b, c} : Finset G), g * u * g⁻¹ ∈ ({a, b, c} : Finset G)) ∧
      (∀ u ∈ ({a, b, c} : Finset G), ∀ w ∈ ({a, b, c} : Finset G), ∃ g : G, g * u * g⁻¹ = w) ∧
      (∀ v ∈ V, ∀ u ∈ ({a, b, c} : Finset G), v * u * v⁻¹ = u) ∧
      ({a, b, c} : Finset G).card = 3 := by
    have h : ∀ v ∈ SV, ∀ u ∈ ({a, b, c} : Finset G), v * u * v⁻¹ = u := by decide +kernel
    exact ⟨by decide +kernel, by decide +kernel, h, by decide +kernel⟩
  have mem : ∀ (X : Type u) [MulAction G X] [IsPretransitive G X] [Nonempty X],
      Nat.card X ∈ ({1, 3, 4, 6, 12} : Finset ℕ) := by
    intro X _ _ _
    obtain ⟨x⟩ := ‹Nonempty X›
    rw [card_eq_index x]
    rcases index_cases (stabilizer G x) with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
      rw [h] <;> decide
  refine ⟨mem, ?_, fun X Y _ _ _ _ _ _ h => unique_action X Y h, ?_,
    ⟨sol11.{0}.2.2.2.2.2.2.2.2.2, ?_⟩, ?_, ?_, onThree⟩
  · have mk : ∀ (H : Subgroup G) (n : ℕ), H.index = n → ∃ (X : Type) (_ : MulAction G X),
        IsPretransitive G X ∧ Nonempty X ∧ Nat.card X = n :=
      fun H n h => ⟨G ⧸ H, inferInstance, inferInstance, ⟨QuotientGroup.mk 1⟩, h⟩
    have idx : ∀ (H : Subgroup G) (k n : ℕ), Nat.card H = k → 0 < k → k * n = 12 → H.index = n := by
      intro H k n hk k0 h
      have := H.card_mul_index
      rw [hk, cardG, ← h] at this
      exact Nat.eq_of_mul_eq_mul_left k0 this
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl
    · exact mk ⊤ _ Subgroup.index_top
    · exact mk V _ (idx V 4 3 card_V (by decide) rfl)
    · exact mk (P 3) _ (idx (P 3) 3 4 (card_P 3) (by decide) rfl)
    · exact mk Aa _ (idx Aa 2 6 card_Aa (by decide) rfl)
    · exact mk ⊥ _ (by rw [Subgroup.index_bot, cardG])
  · intro X _ _ _ h
    have := mem X
    rw [h] at this
    exact absurd this (by decide)
  · have q : ∀ (g : G) (i : Fin 4), g.1 i = i ↔ g ∈ SP i := by decide +kernel
    exact q
  · intro X _ _ _ h v hv x
    have hs : stabilizer G x = V := by
      have h3 : (stabilizer G x).index = 3 := by rw [← card_eq_index x, h]
      rcases index_cases (stabilizer G x) with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨e, -⟩ | ⟨-, h'⟩
      · omega
      · omega
      · omega
      · exact e
      · omega
    exact mem_stabilizer_iff.mp (hs ▸ hv)
  · intro X _ _ _ h x
    have hs : stabilizer G x = ⊥ := by
      have h12 : (stabilizer G x).index = 12 := by rw [← card_eq_index x, h]
      rcases index_cases (stabilizer G x) with ⟨e, -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
      · exact e
      all_goals omega
    refine ⟨fun k l e => ?_, fun w => exists_smul_eq G x w⟩
    have : k⁻¹ * l ∈ stabilizer G x := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]
      exact e.symm
    rw [hs, Subgroup.mem_bot, inv_mul_eq_one] at this
    exact this

/-! ### Exercise 15 -/

/-- `x.grp.zoo.alternating-group-a4.15.solution` -/
theorem sol15 :
    (∀ (K : Type*) [Group K], Nat.card K = 12 →
      (∃ H H' : Subgroup K, Nat.card H = 3 ∧ Nat.card H' = 3 ∧ H ≠ H') →
      Nonempty (K ≃* alternatingGroup (Fin 4))) ∧
    (∃ H : Fin 4 → Subgroup (alternatingGroup (Fin 4)), Function.Injective H ∧
      ∀ L : Subgroup (alternatingGroup (Fin 4)), Nat.card L = 3 ↔ ∃ i, L = H i) := by
  refine ⟨?_, P, P_injective, sol10.{0, 0}.2.2.1.2.2.2⟩
  intro K _ hK ⟨H, H', h, h', ne⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨c3P, -, -, n14, h4⟩ := order_twelve hK
  have syl : ∀ H : Subgroup K, Nat.card H = 3 → ∃ Q : Sylow 3 K, (Q : Subgroup K) = H := by
    intro H h
    have pg : IsPGroup 3 H := IsPGroup.of_card (n := 1) (by rw [h, pow_one])
    obtain ⟨Q, hQ⟩ := pg.exists_le_sylow
    exact ⟨Q, (Subgroup.eq_of_le_of_card_ge hQ (by rw [c3P Q, h])).symm⟩
  have four : Nat.card (Sylow 3 K) = 4 := by
    rcases n14 with e | e
    · have : Subsingleton (Sylow 3 K) := (Nat.card_eq_one_iff_unique.mp e).1
      obtain ⟨Q, hQ⟩ := syl H h
      obtain ⟨Q', hQ'⟩ := syl H' h'
      exact absurd (hQ.symm.trans ((congrArg _ (Subsingleton.elim Q Q')).trans hQ')) ne
    · exact e
  have disj := (h4 four).1
  have norm : ∀ Q : Sylow 3 K, Subgroup.normalizer ((Q : Subgroup K) : Set K) = Q := by
    intro Q
    have i4 : (Subgroup.normalizer ((Q : Subgroup K) : Set K)).index = 4 :=
      (Sylow.card_eq_index_normalizer Q).symm.trans four
    have c := (Subgroup.normalizer ((Q : Subgroup K) : Set K)).card_mul_index
    rw [i4, hK] at c
    exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (by rw [c3P Q]; omega)).symm
  let θ := MulAction.toPermHom K (Sylow 3 K)
  have inj : Function.Injective θ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro k hk
    have mem : ∀ Q : Sylow 3 K, k ∈ (Q : Subgroup K) := by
      intro Q
      have : k • Q = Q := by
        have := Equiv.congr_fun (MonoidHom.mem_ker.mp hk) Q
        simpa [θ] using this
      rw [← norm Q]
      exact Sylow.smul_eq_iff_mem_normalizer.mp this
    obtain ⟨x, y, xy⟩ : ∃ x y : Sylow 3 K, x ≠ y := by
      have : Nontrivial (Sylow 3 K) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
      exact exists_pair_ne _
    have : k ∈ (x : Subgroup K) ⊓ y := ⟨mem x, mem y⟩
    rwa [disj x y xy, Subgroup.mem_bot] at this
  have e : Sylow 3 K ≃ Fin 4 := Finite.equivFinOfCardEq four
  let ψ : K →* Perm (Fin 4) := e.permCongrHom.toMonoidHom.comp θ
  have inj' : Function.Injective ψ := e.permCongrHom.injective.comp inj
  have r : ψ.range = alternatingGroup (Fin 4) := by
    refine Perm.eq_alternatingGroup_of_index_eq_two ?_
    have c := ψ.range.card_mul_index
    have c' : Nat.card ψ.range = 12 := by
      rw [← hK]
      exact (Nat.card_congr (MonoidHom.ofInjective inj').toEquiv).symm
    have p : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    rw [c', p] at c
    omega
  exact ⟨(MonoidHom.ofInjective inj').trans (MulEquiv.subgroupCongr r)⟩

/-! ### Exercise 16 -/

lemma alt_no_index_two (α : Type*) [Fintype α] [DecidableEq α]
    (H : Subgroup (alternatingGroup α)) : H.index ≠ 2 := by
  intro h
  have le : alternatingGroup α ≤ H.map (alternatingGroup α).subtype := by
    conv_lhs => rw [← Perm.closure_three_cycles_eq_alternating]
    rw [Subgroup.closure_le]
    intro s hs
    have hs' : s ∈ alternatingGroup α := Perm.IsThreeCycle.mem_alternatingGroup hs
    have s3 : s ^ 3 = 1 := by
      have := pow_orderOf_eq_one s
      rwa [Perm.IsThreeCycle.orderOf hs] at this
    set t : alternatingGroup α := ⟨s, hs'⟩ with ht
    have t3 : t ^ 3 = 1 := Subtype.ext s3
    have e : (t * t) * (t * t) = t := by
      calc (t * t) * (t * t) = t ^ 3 * t := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        _ = t := by rw [t3, one_mul]
    exact ⟨t, e ▸ Subgroup.mul_self_mem_of_index_two h (t * t), rfl⟩
  have : H = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, e⟩ := le x.2
    have : y = x := Subtype.ext e
    exact this ▸ hy
  rw [this, Subgroup.index_top] at h
  exact absurd h (by decide)

/-- `x.grp.zoo.alternating-group-a4.16.solution` -/
theorem sol16 :
    (∀ n : ℕ, ∀ H : Subgroup (alternatingGroup (Fin n)), H.index ≠ 2) ∧
    (Nat.card (alternatingGroup (Fin 1)) = 1 ∧ Nat.card (alternatingGroup (Fin 2)) = 1 ∧
      Nat.card (alternatingGroup (Fin 3)) = 3) ∧
    (∀ n : ℕ, 2 ≤ n → (alternatingGroup (Fin n)).index = 2 ∧
      ∀ H : Subgroup (Perm (Fin n)), H.index = 2 ↔ H = alternatingGroup (Fin n)) ∧
    (∀ H : Subgroup (Perm (Fin 1)), H.index ≠ 2) ∧
    (∀ n : ℕ, 1 ≤ n → ((∃! H : Subgroup (Perm (Fin n)), H.index = 2) ↔ 2 ≤ n)) := by
  have two : ∀ n : ℕ, 2 ≤ n → (alternatingGroup (Fin n)).index = 2 ∧
      ∀ H : Subgroup (Perm (Fin n)), H.index = 2 ↔ H = alternatingGroup (Fin n) := by
    intro n hn
    have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
    have i2 : (alternatingGroup (Fin n)).index = 2 := alternatingGroup.index_eq_two
    exact ⟨i2, fun H => ⟨Perm.eq_alternatingGroup_of_index_eq_two, fun e => e ▸ i2⟩⟩
  have one : ∀ H : Subgroup (Perm (Fin 1)), H.index ≠ 2 := by
    intro H h
    have : H = ⊤ := by
      rw [eq_top_iff]
      intro x _
      rw [Subsingleton.elim x 1]
      exact H.one_mem
    rw [this, Subgroup.index_top] at h
    exact absurd h (by decide)
  refine ⟨fun n H => alt_no_index_two _ H, ⟨?_, ?_, ?_⟩, two, one, fun n hn => ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · constructor
    · rintro ⟨H, h, -⟩
      by_contra hc
      have : n = 1 := by omega
      subst this
      exact one H h
    · intro h2
      exact ⟨_, (two n h2).1, fun H h => ((two n h2).2 H).mp h⟩

/-! ### Cyclic groups, exercise 1 -/

open AddSubgroup in
/-- `x.grp.zoo.cyclic-groups-and-integers.01.solution` -/
theorem cyc01 :
    (Nat.gcd 12 18 = 6 ∧ addOrderOf (12 : ZMod 18) = 3 ∧
      (zmultiples (12 : ZMod 18) : Set (ZMod 18)) = {0, 6, 12} ∧
      zmultiples (12 : ZMod 18) = zmultiples (6 : ZMod 18)) ∧
    (Nat.gcd 10 18 = 2 ∧ addOrderOf (10 : ZMod 18) = 9) ∧
    ((∀ k : ZMod 18, zmultiples k = ⊤ ↔ k ∈ ({1, 5, 7, 11, 13, 17} : Finset (ZMod 18))) ∧
      ({1, 5, 7, 11, 13, 17} : Finset (ZMod 18)).card = 6 ∧ Nat.totient 18 = 6) ∧
    ((∀ k : ZMod 18, addOrderOf k = 6 ↔ k = 3 ∨ k = 15) ∧ (3 : ZMod 18) ≠ 15 ∧
      (zmultiples (3 : ZMod 18) : Set (ZMod 18)) = {0, 3, 6, 9, 12, 15} ∧
      Nat.totient 6 = 2 ∧ Nat.gcd 3 18 = 3 ∧ Nat.gcd 15 18 = 3) := by
  have ord : ∀ (k : ZMod 18) (n : ℕ), 0 < n →
      (n • k = 0 ∧ ∀ m < n, 0 < m → m • k ≠ 0) → addOrderOf k = n :=
    fun k n hn h => (addOrderOf_eq_iff hn).mpr h
  have o12 : addOrderOf (12 : ZMod 18) = 3 := ord _ _ (by decide) (by decide)
  have o3 : addOrderOf (3 : ZMod 18) = 6 := ord _ _ (by decide) (by decide)
  have set : ∀ (k : ZMod 18) (S : Finset (ZMod 18)), S.card = addOrderOf k →
      (∀ s ∈ S, ∃ n : Fin 18, n.val • k = s) → (zmultiples k : Set (ZMod 18)) = ↑S := by
    intro k S hc hs
    symm
    apply Set.eq_of_subset_of_ncard_le
    · intro s h
      obtain ⟨n, e⟩ := hs s h
      exact e ▸ AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples k) _
    · rw [Set.ncard_coe_finset, hc, ← Nat.card_zmultiples, ← Nat.card_coe_set_eq]
      exact le_rfl
    · exact Set.toFinite _
  have s12 : (zmultiples (12 : ZMod 18) : Set (ZMod 18)) = {0, 6, 12} := by
    rw [set 12 {0, 6, 12} (by rw [o12]; decide) (by decide)]
    simp
  have gen : ∀ k : ZMod 18, zmultiples k = ⊤ ↔ addOrderOf k = 18 := by
    intro k
    rw [← Nat.card_zmultiples]
    constructor
    · intro h
      rw [h, AddSubgroup.card_top, Nat.card_zmod]
    · intro h
      exact AddSubgroup.eq_top_of_card_eq _ (by rw [h, Nat.card_zmod])
  have o18 : ∀ k : ZMod 18, addOrderOf k = 18 ↔
      (18 • k = 0 ∧ ∀ m < 18, 0 < m → m • k ≠ 0) := fun k => addOrderOf_eq_iff (by decide)
  have o6 : ∀ k : ZMod 18, addOrderOf k = 6 ↔
      (6 • k = 0 ∧ ∀ m < 6, 0 < m → m • k ≠ 0) := fun k => addOrderOf_eq_iff (by decide)
  refine ⟨⟨by decide, o12, s12, ?_⟩, ⟨by decide, ord _ _ (by decide) (by decide)⟩,
    ⟨fun k => ?_, by decide, by decide⟩, ⟨fun k => ?_, by decide, ?_, by decide, by decide,
      by decide⟩⟩
  · apply le_antisymm
    · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
      exact ⟨2, by decide⟩
    · rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_zmultiples_iff]
      exact ⟨2, by decide⟩
  · rw [gen, o18]
    revert k
    decide
  · rw [o6]
    revert k
    decide
  · rw [set 3 {0, 3, 6, 9, 12, 15} (by rw [o3]; decide) (by decide)]
    simp

/-! ### Cyclic groups, exercise 2 -/

/-- `x.grp.zoo.cyclic-groups-and-integers.02.solution` -/
theorem cyc02 (n : ℕ) [NeZero n] :
    (∀ k : ZMod n, -k = k ↔ k = 0 ∨ 2 * k.val = n) ∧
    (Even n → (∀ k : ZMod n, -k = k ↔ k = 0 ∨ k = ((n / 2 : ℕ) : ZMod n)) ∧
      ((n / 2 : ℕ) : ZMod n) ≠ 0 ∧ Nat.card {k : ZMod n | addOrderOf k = 2} = 1) ∧
    (¬ Even n → (∀ k : ZMod n, -k = k ↔ k = 0) ∧
      Nat.card {k : ZMod n | addOrderOf k = 2} = 0) := by
  have n0 : n ≠ 0 := NeZero.ne n
  have main : ∀ k : ZMod n, -k = k ↔ k = 0 ∨ 2 * k.val = n := by
    intro k
    have e : -k = k ↔ n ∣ 2 * k.val := by
      rw [neg_eq_iff_add_eq_zero, ← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
        Nat.cast_two, two_mul]
    have lt := ZMod.val_lt k
    rw [e, ← ZMod.val_eq_zero]
    constructor
    · rintro ⟨q, hq⟩
      have : q < 2 := by
        by_contra h
        have : n * 2 ≤ n * q := Nat.mul_le_mul_left n (by omega)
        omega
      interval_cases q <;> omega
    · rintro (h | h)
      · rw [h]; exact dvd_zero _
      · rw [h]
  have two : ∀ k : ZMod n, addOrderOf k = 2 ↔ -k = k ∧ k ≠ 0 := by
    intro k
    rw [neg_eq_iff_add_eq_zero, ← two_nsmul]
    refine ⟨fun h => ⟨h ▸ addOrderOf_nsmul_eq_zero k, fun e => ?_⟩,
      fun h => addOrderOf_eq_prime h.1 h.2⟩
    rw [e, addOrderOf_zero] at h
    exact absurd h (by decide)
  refine ⟨main, fun hn => ?_, fun hn => ?_⟩
  · obtain ⟨m, hm⟩ := hn
    have m0 : m ≠ 0 := by omega
    have h2 : n / 2 = m := by omega
    have hv : ((m : ℕ) : ZMod n).val = m := ZMod.val_cast_of_lt (by omega)
    have ne : ((m : ℕ) : ZMod n) ≠ 0 := by
      intro e
      rw [e, ZMod.val_zero] at hv
      exact m0 hv.symm
    have all : ∀ k : ZMod n, -k = k ↔ k = 0 ∨ k = (m : ZMod n) := by
      intro k
      rw [main]
      refine or_congr_right ⟨fun h => ZMod.val_injective n (by omega), fun h => ?_⟩
      rw [h, hv]; omega
    rw [h2]
    refine ⟨all, ne, ?_⟩
    have : {k : ZMod n | addOrderOf k = 2} = {(m : ZMod n)} := by
      ext k
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff, two, all]
      constructor
      · rintro ⟨h | h, h'⟩
        exacts [absurd h h', h]
      · intro h
        exact ⟨Or.inr h, h ▸ ne⟩
    rw [this]
    simp
  · have all : ∀ k : ZMod n, -k = k ↔ k = 0 := by
      intro k
      rw [main]
      exact or_iff_left fun h => hn ⟨k.val, by omega⟩
    refine ⟨all, ?_⟩
    have : {k : ZMod n | addOrderOf k = 2} = ∅ := by
      ext k
      rw [Set.mem_ofPred_eq, two, all]
      simp
    rw [this]
    simp

/-! ### Cyclic groups, exercise 3 -/

lemma z3_cases : ∀ t : Multiplicative (ZMod 3), t ≠ 1 →
    t = Multiplicative.ofAdd 1 ∨ t = Multiplicative.ofAdd 2 := by decide

lemma z3_sq : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 3)) * Multiplicative.ofAdd 1 =
    Multiplicative.ofAdd 2 := by decide

lemma z3_inv : (Multiplicative.ofAdd 2 : Multiplicative (ZMod 3))⁻¹ = Multiplicative.ofAdd 1 := by
  decide

/-- `x.grp.zoo.cyclic-groups-and-integers.03.solution` -/
theorem cyc03 :
    (∀ (K : Type*) (L : Type*) [Group K] [Group L], Nat.card K = 3 → Nat.card L = 3 →
      Nonempty (K ≃* L)) ∧
    (∀ (K : Type*) [Group K], Nat.card K = 3 → Nonempty (K ≃* Multiplicative (ZMod 3))) ∧
    (∀ (K : Type*) [Group K], Nat.card K = 3 → ∀ x y : K, x ≠ 1 → y ≠ 1 → x ≠ y →
      (∀ z : K, z = 1 ∨ z = x ∨ z = y) ∧ x * y = 1 ∧ y * x = 1 ∧ x * x = y ∧ y * y = x ∧
      orderOf x = 3 ∧ Subgroup.zpowers x = ⊤ ∧
      ∃ e : K ≃* Multiplicative (ZMod 3),
        e 1 = Multiplicative.ofAdd 0 ∧ e x = Multiplicative.ofAdd 1 ∧
        e y = Multiplicative.ofAdd 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have z3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by
    rw [Nat.card_eq_fintype_card]; rfl
  refine ⟨fun K L _ _ h h' => ⟨mulEquivOfPrimeCardEq h h'⟩,
    fun K _ h => ⟨mulEquivOfPrimeCardEq h z3⟩, fun K _ h x y x1 y1 xy => ?_⟩
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  classical
  have : Fintype K := Fintype.ofFinite K
  have all : ∀ z : K, z = 1 ∨ z = x ∨ z = y := by
    intro z
    have c : ({1, x, y} : Finset K).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using xy
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨x1.symm, y1.symm⟩
    have u : ({1, x, y} : Finset K) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [c, ← Nat.card_eq_fintype_card, h])
    have := Finset.mem_univ z
    rw [← u] at this
    simpa using this
  have m1 : x * y = 1 := by
    rcases all (x * y) with e | e | e
    · exact e
    · exact absurd (mul_left_cancel (a := x) (by rw [mul_one]; exact e)) y1
    · exact absurd (mul_right_cancel (b := y) (by rw [one_mul]; exact e)) x1
  have m2 : y * x = 1 := mul_eq_one_comm.mp m1
  have s1 : x * x = y := by
    rcases all (x * x) with e | e | e
    · exact absurd (mul_left_cancel (e.trans m1.symm)) xy
    · exact absurd (mul_left_cancel (a := x) (by rw [mul_one]; exact e)) x1
    · exact e
  have s2 : y * y = x := by
    rcases all (y * y) with e | e | e
    · exact absurd (mul_left_cancel (e.trans m2.symm)) xy.symm
    · exact e
    · exact absurd (mul_left_cancel (a := y) (by rw [mul_one]; exact e)) y1
  have o : orderOf x = 3 := by
    refine orderOf_eq_prime ?_ x1
    rw [pow_succ, pow_two, s1, m2]
  refine ⟨all, m1, m2, s1, s2, o,
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, o, h]), ?_⟩
  let φ : K ≃* Multiplicative (ZMod 3) := mulEquivOfPrimeCardEq h z3
  have fin : ∀ e : K ≃* Multiplicative (ZMod 3), e x = Multiplicative.ofAdd 1 →
      e 1 = Multiplicative.ofAdd 0 ∧ e x = Multiplicative.ofAdd 1 ∧
        e y = Multiplicative.ofAdd 2 := by
    intro e he
    refine ⟨by rw [map_one, ofAdd_zero], he, ?_⟩
    rw [← s1, map_mul, he, z3_sq]
  rcases z3_cases (φ x) (fun e => x1 (φ.injective (e.trans (map_one φ).symm))) with e | e
  · exact ⟨φ, fin φ e⟩
  · refine ⟨φ.trans (MulEquiv.inv _), fin _ ?_⟩
    change (φ x)⁻¹ = _
    rw [e, z3_inv]

end Arche.Lessons.Sol.L8.B11
