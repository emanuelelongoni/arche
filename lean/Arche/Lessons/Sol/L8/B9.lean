import Mathlib
import Arche.Lessons.Zoo.IcosahedronRotations

/-!
Certificates for worked solutions of exercises on `A₅`, `S₅` and `A₄`. The icosahedron exercise uses the action proved in
`Arche.Lessons.Zoo.IcosahedronRotations`.

The points `1, …, n` of the exercises are `0, …, n-1 : Fin n`. Products of permutations are composed
rightmost first. `[a, b, c].formPerm` is the cycle `(a b c)`.
-/

namespace Arche.Lessons.Sol.L8.B9

open Equiv Equiv.Perm Subgroup
open scoped Pointwise

abbrev S := Perm (Fin 5)
abbrev A := alternatingGroup (Fin 5)

lemma cardA : Nat.card A = 60 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]; rfl

instance : IsSimpleGroup A := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])

lemma cardS : Nat.card S = 120 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl

/-! ### x.grp.zoo.a5-and-s5.11.solution -/

lemma trivial_on_small {X : Type*} [Finite X] (hX : Nat.card X ≤ 4) (θ : A →* Perm X) : θ = 1 := by
  classical
  have := Fintype.ofFinite X
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal θ.ker with h | h
  · exfalso
    have inj := (MonoidHom.ker_eq_bot_iff θ).1 h
    have le := Nat.card_le_card_of_injective θ inj
    rw [cardA, Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card] at le
    have := (Nat.factorial_le hX).trans (show Nat.factorial 4 ≤ 24 by decide)
    omega
  · ext1 g
    have : g ∈ θ.ker := h ▸ Subgroup.mem_top g
    exact this

/-- x.grp.zoo.a5-and-s5.11.solution -/
theorem a5_small_actions :
    (∀ (X : Type*) [Finite X] [MulAction A X], Nat.card X ≤ 4 → ∀ (g : A) (x : X), g • x = x) ∧
    (∀ H : Subgroup A, H.index ≠ 2 ∧ H.index ≠ 3 ∧ H.index ≠ 4) := by
  have part : ∀ (X : Type _) [Finite X] [MulAction A X], Nat.card X ≤ 4 →
      ∀ (g : A) (x : X), g • x = x := by
    intro X _ _ hX g x
    have h := DFunLike.congr_fun (trivial_on_small hX (MulAction.toPermHom A X)) g
    exact DFunLike.congr_fun h x
  refine ⟨part, fun H => ?_⟩
  have key : 2 ≤ H.index → H.index ≤ 4 → False := by
    intro h2 h4
    have ne : H ≠ ⊤ := by
      intro h; rw [h, index_top] at h2; omega
    obtain ⟨g, hg⟩ : ∃ g : A, g ∉ H := by
      by_contra h
      push Not at h
      exact ne (eq_top_iff.2 fun x _ => h x)
    have t := trivial_on_small (X := A ⧸ H) h4 (MulAction.toPermHom A (A ⧸ H))
    have h := DFunLike.congr_fun (DFunLike.congr_fun t g) (QuotientGroup.mk 1)
    have h' : (QuotientGroup.mk (g * 1) : A ⧸ H) = QuotientGroup.mk 1 := h
    rw [QuotientGroup.eq] at h'
    exact hg (by simpa using H.inv_mem h')
  exact ⟨fun h => key (by omega) (by omega), fun h => key (by omega) (by omega),
    fun h => key (by omega) (by omega)⟩

/-! ### x.grp.zoo.a5-and-s5.13.solution -/

def ga : A := ⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩
def gb : A := ⟨[0, 2, 4].formPerm, by rw [mem_alternatingGroup]; decide⟩

lemma ga_ord : orderOf ga = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
lemma gb_ord : orderOf gb = 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)
lemma gab_ord : orderOf (ga * gb) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact orderOf_eq_prime (by decide +kernel) (by decide +kernel)

lemma gens : Subgroup.closure ({ga, gb} : Set A) = ⊤ := by
  set H := Subgroup.closure ({ga, gb} : Set A) with hH
  have ha : ga ∈ H := subset_closure (by simp)
  have hb : gb ∈ H := subset_closure (by simp)
  have d : ∀ g ∈ H, orderOf g ∣ Nat.card H := by
    intro g hg
    have := orderOf_dvd_natCard (⟨g, hg⟩ : H)
    rwa [Subgroup.orderOf_mk] at this
  have d2 := d _ ha
  have d3 := d _ hb
  have d5 := d _ (H.mul_mem ha hb)
  rw [ga_ord] at d2
  rw [gb_ord] at d3
  rw [gab_ord] at d5
  have d30 : 30 ∣ Nat.card H := by omega
  have idx := H.index_mul_card
  rw [cardA] at idx
  have pos : 0 < Nat.card H := Nat.card_pos
  obtain ⟨k, hk⟩ := d30
  have : Nat.card H = 60 ∨ Nat.card H = 30 := by
    have : Nat.card H ≤ 60 := cardA ▸ H.card_le_card_group
    omega
  rcases this with h | h
  · exact Subgroup.eq_top_of_card_eq H (by rw [h, cardA])
  · rw [h] at idx
    have : H.Normal := H.normal_of_index_eq_two (by omega)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal H with h' | h'
    · rw [h', Subgroup.card_bot] at h; omega
    · exact h'

lemma centraliser_A : ∀ g : S, (∀ h : S, sign h = 1 → g * h = h * g) → g = 1 := by decide +kernel

lemma card_pairs :
    (((Finset.univ.filter fun x : S => sign x = 1 ∧ x ^ 2 = 1 ∧ x ≠ 1) ×ˢ
      (Finset.univ.filter fun y : S => sign y = 1 ∧ y ^ 3 = 1 ∧ y ≠ 1)).filter
      fun p => (p.1 * p.2) ^ 5 = 1 ∧ p.1 * p.2 ≠ 1).card = 120 := by decide +kernel

/-- The embedding of `A₅` in `S₅` twisted by conjugation with `s`. -/
def emb (s : S) : A →* S := (MulAut.conj s).toMonoidHom.comp A.subtype

lemma emb_inj (s : S) : Function.Injective (emb s) :=
  (MulAut.conj s).injective.comp Subtype.val_injective

lemma emb_injective : Function.Injective emb := by
  intro s t h
  have : t⁻¹ * s = 1 := by
    apply centraliser_A
    intro x hx
    have := DFunLike.congr_fun h ⟨x, mem_alternatingGroup.2 hx⟩
    change s * x * s⁻¹ = t * x * t⁻¹ at this
    calc t⁻¹ * s * x = t⁻¹ * (s * x * s⁻¹) * s := by group
      _ = t⁻¹ * (t * x * t⁻¹) * s := by rw [this]
      _ = x * (t⁻¹ * s) := by group
  exact (inv_mul_eq_one.1 this).symm

lemma card_injective_homs : Nat.card {f : A →* S // Function.Injective f} = 120 := by
  have : Finite (A →* S) := Finite.of_injective (fun f => ⇑f) DFunLike.coe_injective
  have lower : Nat.card S ≤ Nat.card {f : A →* S // Function.Injective f} :=
    Nat.card_le_card_of_injective (fun s => ⟨emb s, emb_inj s⟩) fun s t h =>
      emb_injective (congrArg Subtype.val h)
  have even : ∀ f : A →* S, ∀ g, sign (f g) = 1 := by
    intro f g
    have : sign.comp f = 1 := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (sign.comp f).ker with h | h
      · have inj := (MonoidHom.ker_eq_bot_iff _).1 h
        have le := Nat.card_le_card_of_injective _ inj
        rw [cardA, Nat.card_eq_fintype_card, Fintype.card_units_int] at le
        omega
      · ext1 g
        have : g ∈ (sign.comp f).ker := h ▸ Subgroup.mem_top g
        exact this
    exact DFunLike.congr_fun this g
  let P := (((Finset.univ.filter fun x : S => sign x = 1 ∧ x ^ 2 = 1 ∧ x ≠ 1) ×ˢ
      (Finset.univ.filter fun y : S => sign y = 1 ∧ y ^ 3 = 1 ∧ y ≠ 1)).filter
      fun p => (p.1 * p.2) ^ 5 = 1 ∧ p.1 * p.2 ≠ 1)
  have mem : ∀ f : {f : A →* S // Function.Injective f}, (f.1 ga, f.1 gb) ∈ P := by
    rintro ⟨f, hf⟩
    have ne : ∀ g : A, g ≠ 1 → f g ≠ 1 := fun g hg h => hg (hf (h.trans f.map_one.symm))
    have pw : ∀ (g : A) (n : ℕ), orderOf g = n → f g ^ n = 1 := by
      intro g n h
      rw [← map_pow, ← h, pow_orderOf_eq_one, map_one]
    have n1 : ∀ (g : A) (n : ℕ), orderOf g = n → 1 < n → g ≠ 1 := by
      intro g n h hn e; rw [e, orderOf_one] at h; omega
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ← map_mul]
    exact ⟨⟨⟨even f _, pw _ _ ga_ord, ne _ (n1 _ _ ga_ord (by omega))⟩,
      ⟨even f _, pw _ _ gb_ord, ne _ (n1 _ _ gb_ord (by omega))⟩⟩,
      pw _ _ gab_ord, ne _ (n1 _ _ gab_ord (by omega))⟩
  have upper : Nat.card {f : A →* S // Function.Injective f} ≤ Nat.card P :=
    Nat.card_le_card_of_injective (fun f => ⟨(f.1 ga, f.1 gb), mem f⟩) fun f g h => by
      have h' := Prod.ext_iff.1 (congrArg Subtype.val h)
      apply Subtype.ext
      apply MonoidHom.eq_of_eqOn_dense gens
      rintro x (rfl | rfl)
      · exact h'.1
      · exact h'.2
  rw [Nat.card_eq_fintype_card (α := P), Fintype.card_coe] at upper
  have : P.card = 120 := card_pairs
  rw [cardS] at lower
  omega

lemma homs_A_S : Nat.card (A →* S) = 121 := by
  classical
  have : Finite (A →* S) := Finite.of_injective (fun f => ⇑f) DFunLike.coe_injective
  have := Fintype.ofFinite (A →* S)
  have dich : ∀ f : A →* S, ¬ Function.Injective f ↔ f = 1 := by
    intro f
    constructor
    · intro h
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h' | h'
      · exact absurd ((MonoidHom.ker_eq_bot_iff _).1 h') h
      · ext1 g
        have : g ∈ f.ker := h' ▸ Subgroup.mem_top g
        exact this
    · rintro rfl h
      have : ga = 1 := h rfl
      have o := ga_ord
      rw [this, orderOf_one] at o
      omega
  have one : Nat.card {f : A →* S // ¬ Function.Injective f} = 1 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight dich)]
    exact Nat.card_unique
  have := Nat.card_congr (Equiv.sumCompl fun f : A →* S => Function.Injective f)
  rw [Nat.card_sum, card_injective_homs, one] at this
  omega

lemma homs_S_trivial_on_A (f : S →* A) (x : S) (hx : sign x = 1) : f x = 1 := by
  let g : A →* A := f.comp A.subtype
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal g.ker with h | h
  swap
  · have : (⟨x, mem_alternatingGroup.2 hx⟩ : A) ∈ g.ker := h ▸ Subgroup.mem_top _
    exact this
  exfalso
  have inj := (MonoidHom.ker_eq_bot_iff _).1 h
  have surj := Finite.surjective_of_injective inj
  let s : S := swap 0 1
  have ss : sign s = -1 := sign_swap (by decide)
  obtain ⟨a, ha⟩ := surj (f s)
  set k : S := (a : S)⁻¹ * s with hk
  have fk : f k = 1 := by
    have : f (a : S) = f s := ha
    rw [hk, map_mul, map_inv, this, inv_mul_cancel]
  have sk : sign k = -1 := by
    rw [hk, Perm.sign_mul, sign_inv, mem_alternatingGroup.1 a.2, one_mul, ss]
  have k1 : k = 1 := by
    apply centraliser_A
    intro y hy
    have yA : y ∈ A := mem_alternatingGroup.2 hy
    have cA : k * y * k⁻¹ * y⁻¹ ∈ A := by
      rw [mem_alternatingGroup]
      simp [hy]
    have : (⟨_, cA⟩ : A) = 1 := by
      apply inj
      rw [map_one]
      change f (k * y * k⁻¹ * y⁻¹) = 1
      simp [fk]
    have e : k * y * k⁻¹ * y⁻¹ = 1 := congrArg Subtype.val this
    calc k * y = (k * y * k⁻¹ * y⁻¹) * (y * k) := by group
      _ = y * k := by rw [e, one_mul]
  rw [k1, map_one] at sk
  exact absurd sk (by decide)

lemma conj_swap01 : ∀ x y : Fin 5, x ≠ y → sign (swap x y * swap 0 1 : S) = 1 := by decide

lemma card_sq : (Finset.univ.filter fun t : S => sign t = 1 ∧ t ^ 2 = 1).card = 16 := by
  decide +kernel

lemma homs_S_A : Nat.card (S →* A) = 16 := by
  have hs : sign (swap 0 1 : S) = -1 := sign_swap (by decide)
  have sq : ∀ f : S →* A, (f (swap 0 1)) ^ 2 = 1 := by
    intro f
    rw [← map_pow, sq, swap_mul_self, map_one]
  let ev : (S →* A) → {t : A // t ^ 2 = 1} := fun f => ⟨f (swap 0 1), sq f⟩
  have bij : Function.Bijective ev := by
    constructor
    · intro f g h
      have h' : f (swap 0 1) = g (swap 0 1) := congrArg Subtype.val h
      apply MonoidHom.eq_of_eqOn_dense (s := {σ : S | σ.IsSwap}) Perm.closure_isSwap
      rintro σ ⟨x, y, hxy, rfl⟩
      have e : swap x y = (swap x y * swap 0 1 : S) * swap 0 1 := by
        rw [mul_assoc, swap_mul_self, mul_one]
      have k : ∀ f : S →* A, f (swap x y) = f (swap 0 1) := by
        intro f
        have := congrArg f e
        rw [map_mul, homs_S_trivial_on_A f _ (conj_swap01 x y hxy), one_mul] at this
        exact this
      rw [k f, k g, h']
    · rintro ⟨t, ht⟩
      let j : ℤˣ →* A :=
        { toFun := fun u => if u = 1 then 1 else t
          map_one' := by simp
          map_mul' := by
            intro u v
            have t2 : t * t = 1 := by rwa [pow_two] at ht
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> simp [t2] }
      refine ⟨j.comp sign, Subtype.ext ?_⟩
      change j (sign (swap 0 1 : S)) = t
      rw [hs]
      simp [j, show (-1 : ℤˣ) ≠ 1 by decide]
  rw [Nat.card_eq_of_bijective ev bij]
  have e : {t : A // t ^ 2 = 1} ≃ {t : S // sign t = 1 ∧ t ^ 2 = 1} :=
    { toFun := fun t => ⟨t.1.1, mem_alternatingGroup.1 t.1.2, by
        simpa using congrArg Subtype.val t.2⟩
      invFun := fun t => ⟨⟨t.1, mem_alternatingGroup.2 t.2.1⟩, Subtype.ext (by simpa using t.2.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact card_sq

/-- x.grp.zoo.a5-and-s5.13.solution -/
theorem hom_counts : Nat.card (A →* S) = 121 ∧ Nat.card (S →* A) = 16 ∧
    Nat.card {f : A →* S // Function.Injective f} = 120 ∧
    Nat.card {t : A // orderOf t = 2} = 15 ∧
    (∀ (f : S →* A) (x : S), (sign x = 1 → f x = 1) ∧ (sign x = -1 → f x = f (swap 0 1))) ∧
    (∀ t : A, t ^ 2 = 1 → ∃! f : S →* A, f (swap 0 1) = t) := by
  have hs : sign (swap 0 1 : S) = -1 := sign_swap (by decide)
  have vals : ∀ (f : S →* A) (x : S), sign x = -1 → f x = f (swap 0 1) := by
    intro f x hx
    have h : sign (x * swap 0 1) = 1 := by rw [Perm.sign_mul, hx, hs]; rfl
    have := homs_S_trivial_on_A f _ h
    rw [map_mul] at this
    have e : f (swap 0 1) * f (swap 0 1) = 1 := by rw [← map_mul, swap_mul_self, map_one]
    exact mul_right_cancel (this.trans e.symm)
  refine ⟨homs_A_S, homs_S_A, card_injective_homs, ?_,
    fun f x => ⟨homs_S_trivial_on_A f x, vals f x⟩, ?_⟩
  · have c : (Finset.univ.filter fun x : A => x ^ 2 = 1 ∧ x ≠ 1).card = 15 := by decide +kernel
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun x : A => orderOf_eq_prime_iff),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact c
  · intro t ht
    have t2 : t * t = 1 := by rwa [pow_two] at ht
    let j : ℤˣ →* A :=
      { toFun := fun u => if u = 1 then 1 else t
        map_one' := by simp
        map_mul' := by
          intro u v
          rcases Int.units_eq_one_or u with rfl | rfl <;>
            rcases Int.units_eq_one_or v with rfl | rfl <;> simp [t2] }
    have hj : (j.comp sign) (swap 0 1 : S) = t := by
      change j (sign (swap 0 1 : S)) = t
      rw [hs]
      simp [j, show (-1 : ℤˣ) ≠ 1 by decide]
    refine ⟨j.comp sign, hj, fun f hf => ?_⟩
    ext1 x
    rcases Int.units_eq_one_or (sign x) with h | h
    · rw [homs_S_trivial_on_A f x h, homs_S_trivial_on_A _ x h]
    · rw [vals f x h, vals (j.comp sign) x h, hf, hj]

/-! ### x.grp.zoo.a5-and-s5.14.solution -/

lemma setwise : ∀ T : Finset (Fin 5), T.card = 2 ∨ T.card = 3 →
    (Finset.univ.filter fun σ : S => T.image σ = T).card = 12 := by decide +kernel

lemma card_stab (i : Fin 5) : Nat.card (MulAction.stabilizer S i) = 24 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have : ∀ i : Fin 5, (Finset.univ.filter fun σ : S => σ i = i).card = 24 := by decide +kernel
  convert this i using 2
  ext σ
  simp [MulAction.mem_stabilizer_iff, Perm.smul_def]

lemma stab_iso (i : Fin 5) : Nonempty (MulAction.stabilizer S i ≃* Perm (Fin 4)) := by
  have h : MulAction.stabilizer S i = (Perm.ofSubtype : Perm {x // x ≠ i} →* S).range := by
    ext σ
    rw [MulAction.mem_stabilizer_iff, Perm.smul_def]
    constructor
    · intro hσ
      have inv : ∀ x, σ x ≠ i ↔ x ≠ i := fun x => by
        constructor
        · intro h e; exact h (e ▸ hσ)
        · intro h e; exact h (σ.injective (e.trans hσ.symm))
      refine ⟨σ.subtypePerm inv, Perm.ofSubtype_subtypePerm inv fun x hx e => hx (e ▸ hσ)⟩
    · rintro ⟨τ, rfl⟩
      exact Perm.ofSubtype_apply_of_not_mem τ (by simp)
  have c : Fintype.card {x : Fin 5 // x ≠ i} = 4 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  exact ⟨(MulEquiv.subgroupCongr h).trans
    ((MonoidHom.ofInjective Perm.ofSubtype_injective).symm.trans
      (Fintype.equivFinOfCardEq c).permCongrHom)⟩

lemma fixes_point (H : Subgroup S) (hH : Nat.card H = 24) : ∃ i : Fin 5, H = MulAction.stabilizer S i := by
  classical
  suffices ∃ i : Fin 5, H ≤ MulAction.stabilizer S i by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, Subgroup.eq_of_le_of_card_ge hi (by rw [card_stab, hH])⟩
  set T : Finset (Fin 5) := (MulAction.orbit H (0 : Fin 5)).toFinset with hT
  have inv : ∀ h ∈ H, T.image h = T := by
    intro h hh
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      rw [hT, Set.mem_toFinset] at hy ⊢
      exact MulAction.mem_orbit_of_mem_orbit (⟨h, hh⟩ : H) hy
    · rw [Finset.card_image_of_injective _ h.injective]
  have dvd : T.card ∣ 24 := by
    have := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H (0 : Fin 5)
    rw [hT, Set.toFinset_card, ← hH, Nat.card_eq_fintype_card (α := H), ← this]
    exact Dvd.intro _ rfl
  have pos : 0 < T.card := Finset.card_pos.2 ⟨0, by
    rw [hT, Set.mem_toFinset]; exact MulAction.mem_orbit_self _⟩
  have le : T.card ≤ 5 := by simpa using T.card_le_univ
  have one : ∀ U : Finset (Fin 5), U.card = 1 → (∀ h ∈ H, U.image h = U) →
      ∃ i : Fin 5, H ≤ MulAction.stabilizer S i := by
    intro U hU inv
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 hU
    refine ⟨i, fun h hh => ?_⟩
    have := inv h hh
    rw [Finset.image_singleton, Finset.singleton_inj] at this
    exact this
  have no : T.card = 2 ∨ T.card = 3 → False := by
    intro h23
    have le' : H ≤ (MulAction.stabilizer S T) := fun h hh => by
      rw [MulAction.mem_stabilizer_iff]; exact inv h hh
    have c : Nat.card (MulAction.stabilizer S T) = 12 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [← setwise T h23]
      congr 1
    have := Subgroup.card_le_of_le le'
    omega
  have : T.card ≠ 5 := by
    intro h; rw [h] at dvd; omega
  have cases : T.card = 1 ∨ (T.card = 2 ∨ T.card = 3) ∨ T.card = 4 := by omega
  rcases cases with h | h | h
  · exact one T h inv
  · exact (no h).elim
  · refine one Tᶜ (by rw [Finset.card_compl, h]; rfl) fun g hg => ?_
    have e : Tᶜ.image g = (T.image g)ᶜ := by
      ext x
      obtain ⟨y, rfl⟩ := g.surjective x
      simp [g.injective.eq_iff]
    rw [e, inv g hg]

/-- x.grp.zoo.a5-and-s5.14.solution -/
theorem subgroups_of_order_24 :
    (∀ H : Subgroup S, Nat.card H = 24 ↔ ∃ i : Fin 5, H = MulAction.stabilizer S i) ∧
    Function.Injective (fun i : Fin 5 => MulAction.stabilizer S i) ∧
    Nat.card {H : Subgroup S // Nat.card H = 24} = 5 ∧
    ∀ i : Fin 5, Nonempty (MulAction.stabilizer S i ≃* Perm (Fin 4)) := by
  have iff : ∀ H : Subgroup S, Nat.card H = 24 ↔ ∃ i : Fin 5, H = MulAction.stabilizer S i :=
    fun H => ⟨fixes_point H, fun ⟨i, h⟩ => h ▸ card_stab i⟩
  have inj : Function.Injective (fun i : Fin 5 => MulAction.stabilizer S i) := by
    intro i j h
    have key : ∀ i j : Fin 5, i ≠ j → ∃ σ : S, σ i = i ∧ σ j ≠ j := by decide +kernel
    by_contra ne
    obtain ⟨σ, hi, hj⟩ := key i j ne
    have : σ ∈ MulAction.stabilizer S i := hi
    have e : MulAction.stabilizer S i = MulAction.stabilizer S j := h
    rw [e] at this
    exact hj this
  refine ⟨iff, inj, ?_, stab_iso⟩
  have bij : Function.Bijective
      (fun i : Fin 5 => (⟨MulAction.stabilizer S i, card_stab i⟩ :
        {H : Subgroup S // Nat.card H = 24})) := by
    constructor
    · exact fun i j h => inj (congrArg Subtype.val h)
    · rintro ⟨H, hH⟩
      obtain ⟨i, rfl⟩ := fixes_point H hH
      exact ⟨i, rfl⟩
  rw [← Nat.card_eq_of_bijective _ bij, Nat.card_fin]

/-! ### x.grp.zoo.alternating-group-a4.01.solution -/

abbrev B := alternatingGroup (Fin 4)

lemma ord_eq {G : Type*} [Monoid G] (n : ℕ) (hn : 0 < n) (x : G) :
    orderOf x = n ↔ x ^ n = 1 ∧ ∀ k : Fin n, 0 < k.val → x ^ k.val ≠ 1 := by
  rw [orderOf_eq_iff hn]
  exact and_congr_right fun _ =>
    ⟨fun H k hk => H k.val k.isLt hk, fun H k hk hk0 => H ⟨k, hk⟩ hk0⟩

lemma count_B (n m : ℕ) (hn : 0 < n)
    (h : (Finset.univ.filter fun x : B =>
      x ^ n = 1 ∧ ∀ k : Fin n, 0 < k.val → x ^ k.val ≠ 1).card = m) :
    Nat.card {x : B // orderOf x = n} = m := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (ord_eq n hn)), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact h

lemma B_cases : ∀ x : B, x = 1 ∨ (x ≠ 1 ∧ x ^ 2 = 1) ∨ (x ≠ 1 ∧ x ^ 3 = 1) := by decide +kernel

lemma B_orders (x : B) : orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases B_cases x with h | ⟨h, h2⟩ | ⟨h, h3⟩
  · left; rw [h, orderOf_one]
  · right; left; exact orderOf_eq_prime h2 h
  · right; right; exact orderOf_eq_prime h3 h

lemma B_count2 : Nat.card {x : B // orderOf x = 2} = 3 :=
  count_B 2 3 (by decide) (by decide +kernel)
lemma B_count3 : Nat.card {x : B // orderOf x = 3} = 8 :=
  count_B 3 8 (by decide) (by decide +kernel)

/-- x.grp.zoo.alternating-group-a4.01.solution -/
theorem a4_orders :
    (∀ x : B, orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
    Nat.card {x : B // orderOf x = 1} = 1 ∧ Nat.card {x : B // orderOf x = 2} = 3 ∧
    Nat.card {x : B // orderOf x = 3} = 8 ∧
    (∀ x : B, orderOf x = 2 ↔
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ (x : Perm (Fin 4)) = swap a b * swap c d) ∧
    (∀ x : B, orderOf x = 3 ↔ (x : Perm (Fin 4)).IsThreeCycle) ∧
    Monoid.exponent B = 6 ∧ (∀ x : B, orderOf x ≠ 6) := by
  have dbl : ∀ x : B, (x ≠ 1 ∧ x ^ 2 = 1) ↔
      ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ (x : Perm (Fin 4)) = swap a b * swap c d := by
    decide +kernel
  refine ⟨B_orders, count_B 1 1 (by decide) (by decide +kernel), B_count2, B_count3, ?_, ?_, ?_, ?_⟩
  · intro x
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← dbl, orderOf_eq_prime_iff, and_comm]
  · intro x
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have three : ∀ x : B, (x ^ 3 = 1 ∧ x ≠ 1) ↔ (x : Perm (Fin 4)).IsThreeCycle := by
      unfold IsThreeCycle
      decide +kernel
    rw [orderOf_eq_prime_iff]
    exact three x
  · apply Nat.dvd_antisymm
    · apply Monoid.exponent_dvd_of_forall_pow_eq_one
      intro x
      apply orderOf_dvd_iff_pow_eq_one.1
      rcases B_orders x with h | h | h <;> rw [h] <;> decide
    · have d : ∀ n, 0 < Nat.card {x : B // orderOf x = n} → n ∣ Monoid.exponent B := by
        intro n h
        obtain ⟨⟨x, hx⟩⟩ := (Nat.card_pos_iff.1 h).1
        exact hx ▸ Monoid.order_dvd_exponent x
      have d2 := d 2 (by rw [B_count2]; omega)
      have d3 := d 3 (by rw [B_count3]; omega)
      omega
  · intro x h
    rcases B_orders x with h' | h' | h' <;> omega

/-! ### x.grp.zoo.alternating-group-a4.02.solution -/

lemma central_of_unique {G : Type*} [Group G] (t : G) (ht : orderOf t = 2)
    (uniq : ∀ u : G, orderOf u = 2 → u = t) : t ∈ center G := by
  rw [mem_center_iff]
  intro g
  have h : g * t * g⁻¹ = t := by
    apply uniq
    have := orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective t
    exact this.trans ht
  calc g * t = (g * t * g⁻¹) * g := by group
    _ = t * g := by rw [h]

/-- x.grp.zoo.alternating-group-a4.02.solution -/
theorem a4_involutions :
    (∃ a b : B, (a : Perm (Fin 4)) = swap 0 1 * swap 2 3 ∧ (b : Perm (Fin 4)) = swap 0 2 * swap 1 3 ∧
      a ≠ b ∧ orderOf a = 2 ∧ orderOf b = 2) ∧
    (∀ (G : Type*) [Group G] (t : G), orderOf t = 2 → (∀ u : G, orderOf u = 2 → u = t) →
      t ∈ center G) ∧
    center B = ⊥ ∧
    Nat.card {x : B // orderOf x = 2} = 3 ∧
    (∀ s : Perm (Fin 4), orderOf s = 2 →
      s.IsSwap ∨ ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ s = swap a b * swap c d) ∧
    (∀ s : Perm (Fin 4), s.IsSwap → sign s = -1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have types : ∀ s : Perm (Fin 4), s ^ 2 = 1 → s ≠ 1 →
      (∃ a b : Fin 4, a ≠ b ∧ s = swap a b) ∨
        ∃ a b c d : Fin 4, [a, b, c, d].Nodup ∧ s = swap a b * swap c d := by decide +kernel
  have z : ∀ x : B, (∀ g : B, g * x = x * g) → x = 1 := by decide +kernel
  refine ⟨⟨⟨swap 0 1 * swap 2 3, by rw [mem_alternatingGroup]; decide⟩,
      ⟨swap 0 2 * swap 1 3, by rw [mem_alternatingGroup]; decide⟩, rfl, rfl, by decide +kernel,
      orderOf_eq_prime (by decide +kernel) (by decide +kernel),
      orderOf_eq_prime (by decide +kernel) (by decide +kernel)⟩,
    fun G _ t => central_of_unique t, ?_, B_count2, ?_, ?_⟩
  · rw [eq_bot_iff]
    intro x hx
    exact z x (mem_center_iff.1 hx)
  · intro s hs
    obtain ⟨h2, h1⟩ := orderOf_eq_prime_iff.1 hs
    exact types s h2 h1
  · exact fun s hs => hs.sign_eq

/-! ### x.grp.zoo.alternating-group-a4.03.solution -/

/-- The permutation `(a b)(c d)`. -/
def p (a b c d : Fin 4) (h1 : a ≠ b := by decide) (h2 : c ≠ d := by decide) : B :=
  ⟨swap a b * swap c d, mem_alternatingGroup.2 (by
    rw [Perm.sign_mul, sign_swap h1, sign_swap h2]; exact Int.units_mul_self _)⟩
/-- The 3-cycle `(a b c)`, which is `(a b)(b c)`. -/
def t (a b c : Fin 4) (h1 : a ≠ b := by decide) (h2 : b ≠ c := by decide) : B := p a b b c h1 h2

/-- The ten subgroups, as sets, with points `0, …, 3`. -/
def L : List (Finset B) :=
  [ {1},
    {1, p 0 1 2 3}, {1, p 0 2 1 3}, {1, p 0 3 1 2},
    {1, t 1 2 3, t 1 3 2}, {1, t 0 2 3, t 0 3 2}, {1, t 0 1 3, t 0 3 1}, {1, t 0 1 2, t 0 2 1},
    {1, p 0 1 2 3, p 0 2 1 3, p 0 3 1 2},
    Finset.univ ]

lemma L_one : ∀ s ∈ L, (1 : B) ∈ s := by simp [L]
lemma L_mul : ∀ s ∈ L, ∀ a ∈ s, ∀ b ∈ s, a * b ∈ s := by
  unfold L
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ b _ => Finset.mem_univ _⟩ <;> decide +kernel
lemma L_inv : ∀ s ∈ L, ∀ a ∈ s, a⁻¹ ∈ s := by
  unfold L
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun a _ => Finset.mem_univ _⟩ <;> decide +kernel

lemma mem_two : ∀ g : B, g ^ 2 = 1 → g ≠ 1 → ({1, g} : Finset B) ∈ L ∧ ({1, g} : Finset B).card = 2 := by
  decide +kernel

lemma mem_three : ∀ g : B, g ^ 3 = 1 → g ≠ 1 →
    ({1, g, g ^ 2} : Finset B) ∈ L ∧ ({1, g, g ^ 2} : Finset B).card = 3 := by
  decide +kernel

def V : Finset B := Finset.univ.filter fun g => g ^ 2 = 1

lemma V_mem : V ∈ L ∧ V.card = 4 := by decide +kernel
lemma four_two : ∀ g : B, g ^ 4 = 1 → g ^ 2 = 1 := by decide +kernel
lemma univ_mem : (Finset.univ : Finset B) ∈ L ∧ Fintype.card B = 12 := by decide +kernel
lemma one_mem_L : ({1} : Finset B) ∈ L := by simp [L]
lemma squares : 6 < (Finset.univ.image fun g : B => g ^ 2).card := by decide +kernel

lemma L_sub (H : Subgroup B) : ∃ s ∈ L, ∀ x, x ∈ H ↔ x ∈ s := by
  classical
  set F : Finset B := Finset.univ.filter (· ∈ H) with hF
  have memF : ∀ x, x ∈ F ↔ x ∈ H := by simp [hF]
  have cF : Nat.card H = F.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  suffices F ∈ L from ⟨F, this, fun x => (memF x).symm⟩
  have cB : Nat.card B = 12 := by rw [Nat.card_eq_fintype_card, univ_mem.2]
  have dvd : F.card ∣ 12 := cF ▸ cB ▸ H.card_subgroup_dvd_card
  have le : F.card ≤ 12 := Nat.le_of_dvd (by omega) dvd
  have pos : 0 < F.card := Finset.card_pos.2 ⟨1, (memF 1).2 H.one_mem⟩
  have pw : ∀ g ∈ H, g ^ F.card = 1 := by
    intro g hg
    have := pow_card_eq_one' (G := H) (x := ⟨g, hg⟩)
    rw [cF] at this
    simpa using congrArg Subtype.val this
  have eq : ∀ s : Finset B, s ⊆ F → F.card = s.card → s ∈ L → F ∈ L := by
    intro s sub c hs
    rwa [← Finset.eq_of_subset_of_card_le sub c.le]
  have ne : 1 < F.card → ∃ g ∈ H, g ≠ 1 := by
    intro h
    obtain ⟨g, hg, g1⟩ := Finset.exists_mem_ne h 1
    exact ⟨g, (memF g).1 hg, g1⟩
  have cases : F.card = 1 ∨ F.card = 2 ∨ F.card = 3 ∨ F.card = 4 ∨ F.card = 6 ∨ F.card = 12 := by
    have : ∀ n ≤ 12, 0 < n → n ∣ 12 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ n = 12 := by
      decide
    exact this _ le pos dvd
  rcases cases with h | h | h | h | h | h
  · refine eq {1} ?_ (by simp [h]) one_mem_L
    simp [memF]
  · obtain ⟨g, hg, g1⟩ := ne (by omega)
    have m := mem_two g (by have := pw g hg; rwa [h] at this) g1
    refine eq _ ?_ (by rw [m.2, h]) m.1
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [memF]
    rcases hx with rfl | rfl
    exacts [H.one_mem, hg]
  · obtain ⟨g, hg, g1⟩ := ne (by omega)
    have m := mem_three g (by have := pw g hg; rwa [h] at this) g1
    refine eq _ ?_ (by rw [m.2, h]) m.1
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [memF]
    rcases hx with rfl | rfl | rfl
    exacts [H.one_mem, hg, H.pow_mem hg 2]
  · have sub : F ⊆ V := by
      intro g hg
      simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
      exact four_two g (by have := pw g ((memF g).1 hg); rwa [h] at this)
    rw [Finset.eq_of_subset_of_card_le sub (by rw [V_mem.2, h])]
    exact V_mem.1
  · exfalso
    have idx : H.index = 2 := by
      have := H.index_mul_card
      rw [cF, h, cB] at this
      omega
    have sub : (Finset.univ.image fun g : B => g ^ 2) ⊆ F := by
      intro x hx
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hx
      exact (memF _).2 (H.sq_mem_of_index_two idx g)
    have := Finset.card_le_card sub
    have := squares
    omega
  · rw [Finset.eq_univ_of_card F (by rw [h, univ_mem.2])]
    exact univ_mem.1

def sg (s : Finset B) (hs : s ∈ L) : Subgroup B where
  carrier := s
  one_mem' := L_one s hs
  mul_mem' := fun {a b} ha hb => L_mul s hs a ha b hb
  inv_mem' := fun {a} ha => L_inv s hs a ha

lemma sg_card (s : Finset B) (hs : s ∈ L) : Nat.card (sg s hs) = s.card := by
  change Nat.card {x // x ∈ s} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

lemma count_sub (n : ℕ) : Nat.card {H : Subgroup B // Nat.card H = n} =
    (L.toFinset.filter fun s => s.card = n).card := by
  have f : ∀ s : {s // s ∈ L.toFinset.filter fun s => s.card = n}, s.1 ∈ L ∧ s.1.card = n := by
    intro s
    have := Finset.mem_filter.1 s.2
    exact ⟨List.mem_toFinset.1 this.1, this.2⟩
  let e : {s // s ∈ L.toFinset.filter fun s => s.card = n} → {H : Subgroup B // Nat.card H = n} :=
    fun s => ⟨sg s.1 (f s).1, (sg_card _ _).trans (f s).2⟩
  have bij : Function.Bijective e := by
    constructor
    · intro s u h
      apply Subtype.ext
      apply Finset.coe_injective
      exact congrArg (fun H : {H : Subgroup B // Nat.card H = n} => (H.1 : Set B)) h
    · rintro ⟨H, hH⟩
      obtain ⟨s, hs, h⟩ := L_sub H
      have eq : H = sg s hs := by
        ext x; exact h x
      have c : s.card = n := by rw [← sg_card s hs, ← eq, hH]
      exact ⟨⟨s, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hs, c⟩⟩, Subtype.ext eq.symm⟩
  rw [← Nat.card_eq_of_bijective e bij, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- x.grp.zoo.alternating-group-a4.03.solution -/
theorem a4_subgroups :
    (∀ H : Subgroup B, ∃ s ∈ L, (H : Set B) = s) ∧
    (∀ s ∈ L, ∃ H : Subgroup B, (H : Set B) = s) ∧
    L.Nodup ∧ L.length = 10 ∧ Nat.card (Subgroup B) = 10 ∧
    Nat.card {H : Subgroup B // Nat.card H = 1} = 1 ∧
    Nat.card {H : Subgroup B // Nat.card H = 2} = 3 ∧
    Nat.card {H : Subgroup B // Nat.card H = 3} = 4 ∧
    Nat.card {H : Subgroup B // Nat.card H = 4} = 1 ∧
    Nat.card {H : Subgroup B // Nat.card H = 6} = 0 ∧
    Nat.card {H : Subgroup B // Nat.card H = 12} = 1 := by
  have all : ∀ H : Subgroup B, ∃ s ∈ L, (H : Set B) = s := by
    intro H
    obtain ⟨s, hs, h⟩ := L_sub H
    exact ⟨s, hs, Set.ext h⟩
  have nd : L.Nodup := by decide +kernel
  refine ⟨all, fun s hs => ⟨sg s hs, rfl⟩, nd, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have bij : Function.Bijective (fun s : {s // s ∈ L.toFinset} =>
        sg s.1 (List.mem_toFinset.1 s.2)) := by
      constructor
      · intro s u h
        apply Subtype.ext
        apply Finset.coe_injective
        exact congrArg (fun H : Subgroup B => (H : Set B)) h
      · intro H
        obtain ⟨s, hs, h⟩ := all H
        exact ⟨⟨s, List.mem_toFinset.2 hs⟩, SetLike.coe_injective h.symm⟩
    rw [← Nat.card_eq_of_bijective _ bij, Nat.card_eq_fintype_card, Fintype.card_coe,
      List.toFinset_card_of_nodup nd]
    rfl
  all_goals (rw [count_sub]; decide +kernel)

/-! ### x.grp.zoo.a5-and-s5.15.solution -/

section Icosahedron
open Matrix Arche.Lessons.Linear RotationGroupsOfSolids Arche.Lessons.Zoo.IcosahedronRotations
attribute [local instance] RotationGroupsOfSolids.action

lemma type2 : ∀ x : A, x ^ 2 = 1 → x ≠ 1 →
    (x : S).cycleType = {2, 2} ∧ (Finset.univ.filter fun i => (x : S) i = i).card = 1 := by
  decide +kernel
lemma type3 : ∀ x : A, x ^ 3 = 1 → x ≠ 1 →
    (x : S).cycleType = {3} ∧ (Finset.univ.filter fun i => (x : S) i = i).card = 2 := by
  decide +kernel
lemma type5 : ∀ x : A, x ^ 5 = 1 → x ≠ 1 →
    (x : S).cycleType = {5} ∧ (Finset.univ.filter fun i => (x : S) i = i).card = 0 := by
  decide +kernel

/-- x.grp.zoo.a5-and-s5.15.solution -/
theorem icosahedron_cycle_types :
    ∃ (f : Rot ico ≃* alternatingGroup (Fin 5)) (v : Fin 5 ≃ ↥triples),
      (∀ g i, Set.image g.val.val.mulVec '' (v i).val = (v ((f g).val i)).val) ∧
      (∀ g : Rot ico, g ≠ 1 → orderOf g = 5 ∨ orderOf g = 3 ∨ orderOf g = 2) ∧
      (∀ g : Rot ico, orderOf g = 2 → (f g).val.cycleType = {2, 2} ∧
        Nat.card {i // Set.image g.val.val.mulVec '' (v i).val = (v i).val} = 1) ∧
      (∀ g : Rot ico, orderOf g = 3 → (f g).val.cycleType = {3} ∧
        Nat.card {i // Set.image g.val.val.mulVec '' (v i).val = (v i).val} = 2) ∧
      (∀ g : Rot ico, orderOf g = 5 → (f g).val.cycleType = {5} ∧
        Nat.card {i // Set.image g.val.val.mulVec '' (v i).val = (v i).val} = 0) ∧
      (∃ g : Rot ico, g.val.val = Matrix.diagonal ![-1, -1, 1] ∧ orderOf g = 2 ∧
        Set.image g.val.val.mulVec '' T = T) := by
  obtain ⟨⟨f, v, hv⟩, _, census, _⟩ := actOnFiveInscribedCubes
  have fixed : ∀ g : Rot ico, Nat.card {i // Set.image g.val.val.mulVec '' (v i).val = (v i).val}
      = (Finset.univ.filter fun i => (f g).val i = i).card := by
    intro g
    have e : ∀ i, Set.image g.val.val.mulVec '' (v i).val = (v i).val ↔ (f g).val i = i := by
      intro i
      rw [hv g i]
      exact ⟨fun h => v.injective (Subtype.ext h), fun h => by rw [h]⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight e), Nat.card_eq_fintype_card, Fintype.card_subtype]
  have pw : ∀ (g : Rot ico) (n : ℕ), orderOf g = n → 1 < n → (f g) ^ n = 1 ∧ f g ≠ 1 := by
    intro g n h hn
    constructor
    · rw [← map_pow, ← h, pow_orderOf_eq_one, map_one]
    · intro e
      have : g = 1 := f.injective (e.trans f.map_one.symm)
      rw [this, orderOf_one] at h
      omega
  have two : ∀ g : Rot ico, orderOf g = 2 → (f g).val.cycleType = {2, 2} ∧
      Nat.card {i // Set.image g.val.val.mulVec '' (v i).val = (v i).val} = 1 := by
    intro g h
    rw [fixed]
    exact type2 _ (pw g 2 h (by omega)).1 (pw g 2 h (by omega)).2
  refine ⟨f, v, hv, census.1, two, ?_, ?_, ?_⟩
  · intro g h
    rw [fixed]
    exact type3 _ (pw g 3 h (by omega)).1 (pw g 3 h (by omega)).2
  · intro g h
    rw [fixed]
    exact type5 _ (pw g 5 h (by omega)).1 (pw g 5 h (by omega)).2
  · have val : (Arche.Lessons.Zoo.IcosahedronRotations.D).val.val
        = !![-1, 0, 0; 0, -1, 0; 0, 0, 1] := rfl
    refine ⟨Arche.Lessons.Zoo.IcosahedronRotations.D, ?_, ?_, ?_⟩
    · rw [val]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      apply orderOf_eq_prime
      · apply Subtype.ext
        apply Subtype.ext
        change (!![-1, 0, 0; 0, -1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) ^ 2 = 1
        rw [pow_two]
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
      · intro h
        have := congrFun (congrFun (congrArg (fun g => g.val.val) h) 0) 0
        rw [val] at this
        change (-1 : ℝ) = 1 at this
        norm_num at this
    · rw [val]
      have hz : (!![-1, 0, 0; 0, -1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).mulVec z = z := by
        ext i; fin_cases i <;> simp [z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hx : (!![-1, 0, 0; 0, -1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).mulVec xx = -xx := by
        ext i; fin_cases i <;> simp [xx, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have hy : (!![-1, 0, 0; 0, -1, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ).mulVec yy = -yy := by
        ext i; fin_cases i <;> simp [yy, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp only [T, line, Set.image_insert_eq, Set.image_singleton, mulVec_neg, hz, hx, hy,
        neg_neg, Set.pair_comm (-xx), Set.pair_comm (-yy)]

end Icosahedron

/-! ### x.grp.zoo.a5-and-s5.16.solution -/

/-- A generator of each of the six subgroups of order five: the 5-cycle sending `0` to `1`. -/
def c : Fin 6 → S :=
  ![[0, 1, 2, 3, 4].formPerm, [0, 1, 2, 4, 3].formPerm, [0, 1, 3, 2, 4].formPerm,
    [0, 1, 3, 4, 2].formPerm, [0, 1, 4, 2, 3].formPerm, [0, 1, 4, 3, 2].formPerm]

/-- `g` conjugates the `k`-th subgroup onto the `j`-th. -/
def R (g : S) (k j : Fin 6) : Prop := ∃ m : Fin 5, c j ^ m.val = g * c k * g⁻¹
instance (g : S) (k j : Fin 6) : Decidable (R g k j) := by unfold R; infer_instance

lemma c_pow : ∀ k, c k ^ 5 = 1 ∧ c k ≠ 1 := by decide +kernel

lemma c_ord (k : Fin 6) : orderOf (c k) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact orderOf_eq_prime (c_pow k).1 (c_pow k).2

lemma c_surj : ∀ g : S, g ^ 5 = 1 → g ≠ 1 → ∃ k, ∃ m : Fin 5, g ^ m.val = c k := by
  decide +kernel
lemma c_inj : ∀ j k, (∃ m : Fin 5, c k ^ m.val = c j) → j = k := by decide +kernel

lemma mem_c (x : S) (j : Fin 6) : x ∈ zpowers (c j) ↔ ∃ m : Fin 5, c j ^ m.val = x := by
  constructor
  · intro h
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1
      ((IsOfFinOrder.mem_zpowers_iff_mem_range_orderOf (isOfFinOrder_of_finite (c j))).1 h)
    rw [Finset.mem_range, c_ord] at hn
    exact ⟨⟨n, hn⟩, rfl⟩
  · rintro ⟨m, rfl⟩
    exact pow_mem (mem_zpowers _) _

abbrev X := {H : Subgroup S // Nat.card H = 5}

def six (k : Fin 6) : X := ⟨zpowers (c k), by rw [Nat.card_zpowers, c_ord]⟩

lemma six_bij : Function.Bijective six := by
  constructor
  · intro j k h
    have h' : zpowers (c j) = zpowers (c k) := congrArg Subtype.val h
    exact c_inj j k ((mem_c _ _).1 (h' ▸ mem_zpowers (c j)))
  · rintro ⟨H, hH⟩
    have : H ≠ ⊥ := by
      intro h; rw [h, Subgroup.card_bot] at hH; omega
    obtain ⟨⟨g, hg⟩, hg1⟩ := H.ne_bot_iff_exists_ne_one.1 this
    have g1 : g ≠ 1 := fun h => hg1 (Subtype.ext h)
    have g5 : g ^ 5 = 1 := by
      have := pow_card_eq_one' (G := H) (x := ⟨g, hg⟩)
      rw [hH] at this
      simpa using congrArg Subtype.val this
    obtain ⟨k, m, h⟩ := c_surj g g5 g1
    refine ⟨k, Subtype.ext ?_⟩
    apply Subgroup.eq_of_le_of_card_ge
    · change zpowers (c k) ≤ H
      rw [zpowers_le, ← h]
      exact H.pow_mem hg _
    · change Nat.card H ≤ Nat.card (zpowers (c k))
      rw [hH, Nat.card_zpowers, c_ord]

noncomputable def E : Fin 6 ≃ X := Equiv.ofBijective six six_bij

/-- The action of `S₅` on its subgroups of order five by conjugation. -/
def act : S →* Perm X where
  toFun g := (MulAut.conj g).mapSubgroup.toEquiv.subtypeEquiv fun H => by
    change _ ↔ Nat.card (H.map (MulAut.conj g).toMonoidHom) = 5
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
  map_one' := by
    ext H x
    change x ∈ H.1.map (MulAut.conj (1 : S)).toMonoidHom ↔ x ∈ H.1
    simp [Subgroup.mem_map]
  map_mul' g h := by
    ext H x
    change x ∈ H.1.map (MulAut.conj (g * h)).toMonoidHom ↔
      x ∈ (H.1.map (MulAut.conj h).toMonoidHom).map (MulAut.conj g).toMonoidHom
    rw [Subgroup.map_map, map_mul]
    rfl

lemma act_val (g : S) (H : X) : (act g H).1 = H.1.map (MulAut.conj g).toMonoidHom := rfl

noncomputable def ψ : S →* Perm (Fin 6) := (E.symm.permCongrHom : Perm X →* Perm (Fin 6)).comp act

lemma E_psi (g : S) (k : Fin 6) : E (ψ g k) = act g (E k) := by
  change E (E.symm (act g (E k))) = _
  rw [Equiv.apply_symm_apply]

lemma psi_iff (g : S) (k j : Fin 6) : ψ g k = j ↔ R g k j := by
  have e : ψ g k = j ↔ (act g (six k)).1 = zpowers (c j) := by
    rw [← E.injective.eq_iff, E_psi, Subtype.ext_iff]
    rfl
  have m : (act g (six k)).1 = zpowers (g * c k * g⁻¹) := by
    rw [act_val]
    exact MonoidHom.map_zpowers _ _
  have o : Nat.card (zpowers (g * c k * g⁻¹)) = 5 := m ▸ (act g (six k)).2
  rw [e, m]
  unfold R
  rw [← mem_c]
  constructor
  · intro h; rw [← h]; exact mem_zpowers _
  · intro h
    apply Subgroup.eq_of_le_of_card_ge (zpowers_le.2 h)
    rw [o, Nat.card_zpowers, c_ord]

lemma R_trans : ∀ k j, ∃ g : S, sign g = 1 ∧ R g k j := by decide +kernel
lemma R_faithful : ∀ g : S, (∀ k, R g k k) → g = 1 := by decide +kernel
lemma R_affine : ∀ g : S, R g 0 0 ↔ ∃ a b : Fin 5, a ≠ 0 ∧ ∀ i, g i = a * i + b := by
  decide +kernel
lemma R_card : (Finset.univ.filter fun g : S => R g 0 0).card = 20 := by decide +kernel
lemma R_inv : ∀ g : S, R g 0 0 → g ^ 2 = 1 → g ≠ 1 → ∃ b : Fin 5, ∀ i, g i = b - i := by
  decide +kernel
lemma R_inv' : ∀ b : Fin 5, ∃ g : S, R g 0 0 ∧ g ^ 2 = 1 ∧ g ≠ 1 ∧ ∀ i, g i = b - i := by
  decide +kernel
lemma R_double : ∀ k, ∀ g : S, R g k k → g ^ 2 = 1 → g ≠ 1 →
    sign g = 1 ∧ (Finset.univ.filter fun i => g i = i).card = 1 := by decide +kernel
lemma R_swap : ∀ x y : Fin 5, x ≠ y → ∀ k, ¬ R (swap x y) k k := by decide +kernel
lemma R_five : ∀ g : S, g ^ 5 = 1 → g ≠ 1 → ∀ k, (R g k k ↔ ∃ m : Fin 5, c k ^ m.val = g) := by
  decide +kernel

lemma psi_inj : Function.Injective ψ := by
  rw [injective_iff_map_eq_one]
  intro g h
  exact R_faithful g fun k => (psi_iff g k k).1 (by rw [h]; rfl)

lemma psi_even (g : S) (hg : sign g = 1) : sign (ψ g) = 1 := by
  let f : A →* ℤˣ := sign.comp (ψ.comp A.subtype)
  have : f = 1 := by
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker with h | h
    · have inj := (MonoidHom.ker_eq_bot_iff _).1 h
      have le := Nat.card_le_card_of_injective _ inj
      rw [cardA, Nat.card_eq_fintype_card, Fintype.card_units_int] at le
      omega
    · ext1 x
      have : x ∈ f.ker := h ▸ Subgroup.mem_top x
      exact this
  have h2 := DFunLike.congr_fun this ⟨g, mem_alternatingGroup.2 hg⟩
  simp only [f, MonoidHom.comp_apply, MonoidHom.one_apply, Subgroup.coe_subtype] at h2
  exact h2

lemma prime_type (s : Perm (Fin 6)) (p : ℕ) (hp : p.Prime) (hs : orderOf s = p) :
    ∃ n, s.cycleType = Multiset.replicate (n + 1) p ∧ (n + 1) * p = s.supportFinset.card ∧
      s.supportFinset.card ≤ 6 := by
  obtain ⟨n, hn⟩ := cycleType_prime_order (hs ▸ hp : (orderOf s).Prime)
  rw [hs] at hn
  refine ⟨n, hn, ?_, by simpa using s.supportFinset.card_le_univ⟩
  rw [← s.sum_cycleType, hn, Multiset.sum_replicate, smul_eq_mul]

/-- x.grp.zoo.a5-and-s5.16.solution -/
theorem conjugation_on_sylow_five :
    Nat.card X = 6 ∧
    (∀ (g : S) (H : X), (act g H).1 = H.1.map (MulAut.conj g).toMonoidHom) ∧
    (∀ H K : X, ∃ g : S, sign g = 1 ∧ act g H = K) ∧
    Function.Injective act ∧
    (∃ P : X, P.1 = zpowers [0, 1, 2, 3, 4].formPerm ∧
      (∀ g : S, act g P = P ↔ g ∈ normalizer (P.1 : Set S)) ∧
      (∀ g : S, act g P = P ↔ ∃ a b : Fin 5, a ≠ 0 ∧ ∀ i, g i = a * i + b) ∧
      Nat.card {g : S // act g P = P} = 20 ∧
      (∀ g : S, act g P = P → orderOf g = 2 → ∃ b : Fin 5, ∀ i, g i = b - i) ∧
      (∀ b : Fin 5, ∃ g : S, act g P = P ∧ orderOf g = 2 ∧ ∀ i, g i = b - i)) ∧
    (∀ (H : X) (g : S), act g H = H → orderOf g = 2 →
      sign g = 1 ∧ (Finset.univ.filter fun i => g i = i).card = 1) ∧
    (∃ φ : S →* Perm (Fin 6), ∃ e : Fin 6 ≃ X,
      (∀ g k, e (φ g k) = act g (e k)) ∧ Function.Injective φ ∧
      Nonempty (S ≃* φ.range) ∧ Nat.card φ.range = 120 ∧ φ.range.index = 6 ∧
      (∀ i, ∃ s ∈ φ.range, s i ≠ i) ∧
      (∀ i : Fin 6, Nat.card (MulAction.stabilizer (Perm (Fin 6)) i) = 120 ∧
        Nonempty (MulAction.stabilizer (Perm (Fin 6)) i ≃* S)) ∧
      (∀ (i : Fin 6) (τ : Perm (Fin 6)),
        φ.range.map (MulAut.conj τ).toMonoidHom ≠ MulAction.stabilizer (Perm (Fin 6)) i) ∧
      (∀ t : S, t.IsSwap → (∀ k, φ t k ≠ k) ∧ (φ t).cycleType = {2, 2, 2} ∧ sign (φ t) = -1) ∧
      ¬ φ.range ≤ alternatingGroup (Fin 6) ∧
      A.map φ ≤ alternatingGroup (Fin 6) ∧
      (∀ i j, ∃ g ∈ A, φ g i = j) ∧
      (∀ g : S, g.IsThreeCycle → orderOf (φ g) = 3 ∧
        ((φ g).cycleType = {3} ∨ (φ g).cycleType = {3, 3}) ∧ sign (φ g) = 1) ∧
      (∀ g : S, orderOf g = 5 → (φ g).cycleType = {5} ∧
        ∀ k, φ g k = k ↔ g ∈ (e k).1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have fixE : ∀ (g : S) (k : Fin 6), act g (E k) = E k ↔ R g k k := by
    intro g k
    rw [← E_psi, E.injective.eq_iff, psi_iff]
  have tr : ∀ i j, ∃ g : S, sign g = 1 ∧ ψ g i = j := by
    intro i j
    obtain ⟨g, h1, h2⟩ := R_trans i j
    exact ⟨g, h1, (psi_iff _ _ _).2 h2⟩
  have trX : ∀ H K : X, ∃ g : S, sign g = 1 ∧ act g H = K := by
    intro H K
    obtain ⟨i, rfl⟩ := E.surjective H
    obtain ⟨j, rfl⟩ := E.surjective K
    obtain ⟨g, h1, h2⟩ := tr i j
    exact ⟨g, h1, by rw [← E_psi, h2]⟩
  have actinj : Function.Injective act := by
    intro g h e
    apply psi_inj
    change (E.symm.permCongrHom : Perm X →* Perm (Fin 6)) (act g) = _
    rw [e]; rfl
  have c0 : (E 0).1 = zpowers [0, 1, 2, 3, 4].formPerm := rfl
  have norm : ∀ g : S, act g (E 0) = E 0 ↔ g ∈ normalizer ((E 0).1 : Set S) := by
    intro g
    rw [Subtype.ext_iff, act_val, mem_normalizer_iff]
    constructor
    · intro h x
      have : (x ∈ (E 0).1) ↔ (MulAut.conj g) x ∈ (E 0).1.map (MulAut.conj g).toMonoidHom :=
        (Subgroup.mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom)
          (MulAut.conj g).injective).symm
      rw [h] at this
      exact this
    · intro h
      ext y
      obtain ⟨x, rfl⟩ := (MulAut.conj g).surjective y
      exact (Subgroup.mem_map_iff_mem (f := (MulAut.conj g).toMonoidHom)
          (MulAut.conj g).injective).trans (h x)
  have card20 : Nat.card {g : S // act g (E 0) = E 0} = 20 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun g => fixE g 0), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
    exact R_card
  have c6 : Nat.card X = 6 := by rw [← Nat.card_congr E, Nat.card_fin]
  have rangecard : Nat.card ψ.range = 120 := by
    rw [← Nat.card_congr (MonoidHom.ofInjective psi_inj).toEquiv, cardS]
  have idx : ψ.range.index = 6 := by
    have := ψ.range.index_mul_card
    rw [rangecard, Nat.card_eq_fintype_card (α := Perm (Fin 6)), Fintype.card_perm,
      Fintype.card_fin, show Nat.factorial 6 = 720 from rfl] at this
    omega
  have nofix : ∀ i : Fin 6, ∃ s ∈ ψ.range, s i ≠ i := by
    intro i
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨g, -, h⟩ := tr i j
    exact ⟨ψ g, ⟨g, rfl⟩, h.symm ▸ hj⟩
  have stab : ∀ i : Fin 6, Nat.card (MulAction.stabilizer (Perm (Fin 6)) i) = 120 ∧
      Nonempty (MulAction.stabilizer (Perm (Fin 6)) i ≃* S) := by
    intro i
    have h : MulAction.stabilizer (Perm (Fin 6)) i =
        (Perm.ofSubtype : Perm {x // x ≠ i} →* Perm (Fin 6)).range := by
      ext σ
      rw [MulAction.mem_stabilizer_iff, Perm.smul_def]
      constructor
      · intro hσ
        have inv : ∀ x, σ x ≠ i ↔ x ≠ i := fun x => by
          constructor
          · intro h e; exact h (e ▸ hσ)
          · intro h e; exact h (σ.injective (e.trans hσ.symm))
        exact ⟨σ.subtypePerm inv, Perm.ofSubtype_subtypePerm inv fun x hx e => hx (e ▸ hσ)⟩
      · rintro ⟨τ, rfl⟩
        exact Perm.ofSubtype_apply_of_not_mem τ (by simp)
    have card5 : Fintype.card {x : Fin 6 // x ≠ i} = 5 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have iso : MulAction.stabilizer (Perm (Fin 6)) i ≃* S :=
      (MulEquiv.subgroupCongr h).trans
        ((MonoidHom.ofInjective Perm.ofSubtype_injective).symm.trans
          (Fintype.equivFinOfCardEq card5).permCongrHom)
    exact ⟨(Nat.card_congr iso.toEquiv).trans cardS, ⟨iso⟩⟩
  have notconj : ∀ (i : Fin 6) (τ : Perm (Fin 6)),
      ψ.range.map (MulAut.conj τ).toMonoidHom ≠ MulAction.stabilizer (Perm (Fin 6)) i := by
    intro i τ h
    obtain ⟨g, -, hg⟩ := tr (τ⁻¹ i) (τ⁻¹ (swap i (i + 1) i))
    have mem : τ * ψ g * τ⁻¹ ∈ MulAction.stabilizer (Perm (Fin 6)) i :=
      h ▸ Subgroup.mem_map_of_mem _ ⟨g, rfl⟩
    have fx : (τ * ψ g * τ⁻¹) i = i := mem
    rw [Perm.mul_apply, Perm.mul_apply, hg, show ∀ x, τ (τ⁻¹ x) = x from τ.apply_symm_apply, swap_apply_left] at fx
    have : ∀ i : Fin 6, i + 1 ≠ i := by decide
    exact this i fx
  have swaps : ∀ t : S, t.IsSwap →
      (∀ k, ψ t k ≠ k) ∧ (ψ t).cycleType = {2, 2, 2} ∧ sign (ψ t) = -1 := by
    rintro t ⟨x, y, hxy, rfl⟩
    have nf : ∀ k, ψ (swap x y) k ≠ k := fun k h => R_swap x y hxy k ((psi_iff _ _ _).1 h)
    have o : orderOf (ψ (swap x y)) = 2 := by
      rw [orderOf_injective ψ psi_inj]
      exact (Perm.IsSwap.orderOf ⟨x, y, hxy, rfl⟩)
    have supp : (ψ (swap x y)).supportFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun k => Perm.mem_supportFinset_iff.2 (nf k)
    obtain ⟨n, hn, hs, -⟩ := prime_type _ 2 Nat.prime_two o
    rw [supp, Finset.card_univ, Fintype.card_fin] at hs
    have n2 : n = 2 := by omega
    subst n2
    have ct : (ψ (swap x y)).cycleType = {2, 2, 2} := hn
    refine ⟨nf, ct, ?_⟩
    rw [sign_of_cycleType, ct]
    rfl
  refine ⟨c6, act_val, trX, actinj, ⟨E 0, c0, norm, fun g => (fixE g 0).trans (R_affine g), card20,
    ?_, ?_⟩, ?_, ψ, E, E_psi, psi_inj, ⟨MonoidHom.ofInjective psi_inj⟩, rangecard, idx, nofix,
    stab, notconj, swaps, ?_, ?_, ?_, ?_, ?_⟩
  · intro g h o
    obtain ⟨h2, h1⟩ := orderOf_eq_prime_iff.1 o
    exact R_inv g ((fixE g 0).1 h) h2 h1
  · intro b
    obtain ⟨g, h0, h2, h1, h⟩ := R_inv' b
    exact ⟨g, (fixE g 0).2 h0, orderOf_eq_prime h2 h1, h⟩
  · intro H g h o
    obtain ⟨k, rfl⟩ := E.surjective H
    obtain ⟨h2, h1⟩ := orderOf_eq_prime_iff.1 o
    exact R_double k g ((fixE g k).1 h) h2 h1
  · intro h
    have := h (⟨swap 0 1, rfl⟩ : ψ (swap 0 1) ∈ ψ.range)
    rw [mem_alternatingGroup, (swaps _ ⟨0, 1, by decide, rfl⟩).2.2] at this
    exact absurd this (by decide)
  · rintro _ ⟨g, hg, rfl⟩
    exact mem_alternatingGroup.2 (psi_even g (mem_alternatingGroup.1 hg))
  · intro i j
    obtain ⟨g, h1, h2⟩ := tr i j
    exact ⟨g, mem_alternatingGroup.2 h1, h2⟩
  · intro g hg
    have o : orderOf (ψ g) = 3 := by
      rw [orderOf_injective ψ psi_inj, hg.orderOf]
    refine ⟨o, ?_, psi_even g hg.sign⟩
    obtain ⟨n, hn, hs, le⟩ := prime_type _ 3 Nat.prime_three o
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl
    · exact Or.inl hn
    · exact Or.inr hn
  · intro g o
    have o' : orderOf (ψ g) = 5 := by rw [orderOf_injective ψ psi_inj, o]
    obtain ⟨n, hn, hs, le⟩ := prime_type _ 5 Nat.prime_five o'
    have : n = 0 := by omega
    subst this
    refine ⟨hn, fun k => ?_⟩
    obtain ⟨h5, h1⟩ := orderOf_eq_prime_iff.1 o
    rw [psi_iff, R_five g h5 h1, ← mem_c]
    rfl

end Arche.Lessons.Sol.L8.B9
