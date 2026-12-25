import Arche.Lessons.Next.N1Cancel.FiniteRings
import Arche.Lessons.Next.N1Cancel.Addition
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# All rings with four elements

`x.ring.cancel.four-elements.solution`. Rings have an identity; commutativity is proved, not assumed.
The ring `S` of the matrices with rows `(x, y)` and `(0, x)` over `ℤ/2` comes from `Addition.lean`.
-/

namespace Arche.Lessons.Next.N1Cancel.FourElements

open FiniteRings Addition

universe u v

/-! ### Step 1: rings with `p ^ 2` elements -/

section PrimeSquare

variable {R : Type u} [Ring R] {p : ℕ}

/-- The characteristic is `p` or `p ^ 2`. -/
theorem char_cases (hp : p.Prime) (hR : Nat.card R = p ^ 2) :
    ringChar R = p ∨ ringChar R = p ^ 2 := by
  obtain ⟨k, hk, hc⟩ := (Nat.dvd_prime_pow hp).mp (char_dvd hR)
  interval_cases k
  · exfalso
    have h1 : (1 : R) = 0 := by
      have h := ringChar.Nat.cast_ringChar (R := R)
      rwa [hc, pow_zero, Nat.cast_one] at h
    have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
    have hle : Nat.card R ≤ 1 := Finite.card_le_one_iff_subsingleton.mpr this
    have := hp.two_le
    nlinarith
  · exact Or.inl (by rw [hc, pow_one])
  · exact Or.inr hc

/-- If the characteristic is `p` and `a` is not a multiple of `1`, then the `p ^ 2` elements `k + l a`
with `0 ≤ k, l < p` are different and are all elements. -/
theorem span (hp : p.Prime) (hR : Nat.card R = p ^ 2) (hc : ringChar R = p) {a : R}
    (ha : a ∉ Set.range (Int.cast : ℤ → R)) :
    Set.InjOn (fun v : ℕ × ℕ => (v.1 : R) + v.2 * a) (Set.Iio p ×ˢ Set.Iio p) ∧
      ∀ x : R, ∃ k < p, ∃ l < p, (k : R) + l * a = x := by
  have : CharP R p := by rw [← hc]; exact ringChar.charP R
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hR]; exact pow_ne_zero _ hp.ne_zero)
  have inj : Set.InjOn (fun v : ℕ × ℕ => (v.1 : R) + v.2 * a) (Set.Iio p ×ˢ Set.Iio p) := by
    rintro ⟨k, l⟩ ⟨hk, hl⟩ ⟨k', l'⟩ ⟨hk', hl'⟩ h
    simp only [Set.mem_Iio] at hk hl hk' hl' h
    have hll : l = l' := by
      by_contra hne
      -- an inverse `m` of `l - l'` modulo `p`
      have hnd : ¬ (p : ℤ) ∣ (l : ℤ) - l' := by
        intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      obtain ⟨u, m, hum⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hnd
      apply ha
      refine ⟨m * ((k' : ℤ) - k), ?_⟩
      have h1 : ((u * p + m * ((l : ℤ) - l') : ℤ) : R) = 1 := by rw [hum, Int.cast_one]
      push_cast at h1 ⊢
      rw [CharP.cast_eq_zero R p, mul_zero, zero_add] at h1
      have h2 : ((k' : R) - k) = ((l : R) - l') * a := by
        rw [sub_mul, sub_eq_sub_iff_add_eq_add, add_comm (k' : R) _, ← add_comm (k : R) _,
          add_comm _ (k' : R)]
        exact h.symm
      rw [h2, ← mul_assoc, h1, one_mul]
    subst hll
    have hkk : (k : R) = k' := add_right_cancel h
    have := (CharP.cast_eq_iff_mod_eq R p).mp hkk
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at this
    rw [this]
  refine ⟨inj, fun x => ?_⟩
  have himg : (fun v : ℕ × ℕ => (v.1 : R) + v.2 * a) '' (Set.Iio p ×ˢ Set.Iio p) = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
    rw [inj.ncard_image, Set.ncard_univ, hR, Set.ncard_prod, ← Finset.coe_Iio,
      Set.ncard_coe_finset, Nat.card_Iio, pow_two]
  obtain ⟨⟨k, l⟩, ⟨hk, hl⟩, h⟩ := himg ▸ Set.mem_univ x
  exact ⟨k, hk, l, hl, h⟩

/-- Part (a). -/
theorem comm_prime_sq (hp : p.Prime) (hR : Nat.card R = p ^ 2) (x y : R) : x * y = y * x := by
  have : Finite R := Nat.finite_of_card_ne_zero (by rw [hR]; exact pow_ne_zero _ hp.ne_zero)
  rcases char_cases hp hR with hc | hc
  · by_cases hall : ∀ a : R, a ∈ Set.range (Int.cast : ℤ → R)
    · obtain ⟨k, rfl⟩ := hall x
      exact Int.cast_commute k y
    · push Not at hall
      obtain ⟨a, ha⟩ := hall
      obtain ⟨k, -, l, -, rfl⟩ := (span hp hR hc ha).2 x
      obtain ⟨k', -, l', -, rfl⟩ := (span hp hR hc ha).2 y
      have hay : Commute a ((k' : R) + l' * a) :=
        (Nat.cast_commute k' a).symm.add_right
          ((Nat.cast_commute l' a).symm.mul_right (Commute.refl a))
      exact (Nat.cast_commute k _).add_left ((Nat.cast_commute l _).mul_left hay)
  · obtain ⟨k, -, rfl⟩ := (multiples_all hR hc).2 x
    exact Nat.cast_commute k y

end PrimeSquare

/-! ### Step 2: the possible squares -/

/-- `R` has four elements `0, 1, a, a + 1`, with `1 + 1 = 0` and `a ^ 2 = u + v a`. -/
def Shape (R : Type u) [Ring R] (u v : ℕ) : Prop :=
  Nat.card R = 4 ∧ (1 + 1 : R) = 0 ∧
    ∃ a : R, (∀ x, x = 0 ∨ x = 1 ∨ x = a ∨ x = a + 1) ∧ a * a = u + v * a

/-- A ring with four elements is `ℤ/4`, or `a ^ 2` is `0`, `a` or `a + 1`. -/
theorem shapes {R : Type u} [Ring R] (hR : Nat.card R = 4) :
    Nonempty (R ≃+* ZMod 4) ∨ Shape R 0 0 ∨ Shape R 0 1 ∨ Shape R 1 1 := by
  have hR' : Nat.card R = 2 ^ 2 := hR
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  rcases char_cases Nat.prime_two hR' with hc | hc
  swap
  · obtain ⟨f, -⟩ := residue_iso hR hc
    exact Or.inl ⟨f.symm⟩
  right
  have h2 : (1 + 1 : R) = 0 := by
    have h := ringChar.Nat.cast_ringChar (R := R)
    rw [hc, Nat.cast_two] at h
    rw [one_add_one_eq_two, h]
  have two (x : R) : x + x = 0 := by rw [← two_mul, ← one_add_one_eq_two, h2, zero_mul]
  -- the multiples of one are `0` and `1`
  have mult : Set.range (Int.cast : ℤ → R) ⊆ {0, 1} := by
    rintro _ ⟨k, rfl⟩
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left; push_cast; rw [two_mul, two]
    · right; push_cast; rw [two_mul, two, zero_add]; rfl
  have all : ∀ a : R, a ≠ 0 → a ≠ 1 → ∀ x, x = 0 ∨ x = 1 ∨ x = a ∨ x = a + 1 := by
    intro a h0 h1 x
    have ha : a ∉ Set.range (Int.cast : ℤ → R) := fun h => (mult h).elim h0 h1
    obtain ⟨k, hk, l, hl, rfl⟩ := (span Nat.prime_two hR' hc ha).2 x
    interval_cases k <;> interval_cases l <;> simp [add_comm]
  obtain ⟨a, h0, h1⟩ : ∃ a : R, a ≠ 0 ∧ a ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : (Set.univ : Set R) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · exact Or.inl hx
      · exact Or.inr (h x hx)
    have h3 := Set.ncard_le_ncard hsub (Set.toFinite _)
    have h4 : ({0, 1} : Set R).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    rw [Set.ncard_univ, hR] at h3
    omega
  rcases all a h0 h1 (a * a) with h | h | h | h
  · exact Or.inl ⟨hR, h2, a, all a h0 h1, by simp [h]⟩
  · -- `a ^ 2 = 1`: the element `a + 1` takes the place of `a`
    refine Or.inl ⟨hR, h2, a + 1, all (a + 1) (fun h' => h1 ?_) (fun h' => h0 ?_), ?_⟩
    · exact add_right_cancel (h'.trans h2.symm)
    · exact add_eq_right.mp h'
    · calc (a + 1) * (a + 1) = a * a + (a + a) + 1 := by noncomm_ring
        _ = ((0 : ℕ) : R) + (0 : ℕ) * (a + 1) := by rw [h, two, add_zero, h2]; simp
  · exact Or.inr (Or.inl ⟨hR, h2, a, all a h0 h1, by simp [h]⟩)
  · exact Or.inr (Or.inr ⟨hR, h2, a, all a h0 h1, by simp [h, add_comm]⟩)

/-- Coordinates: `(k, l) ↦ k + l a` is an additive bijection, and the value of `a ^ 2` determines all
products. -/
theorem coordinates {R : Type u} [CommRing R] {u v : ℕ} (h : Shape R u v) :
    ∃ E : ZMod 2 × ZMod 2 ≃+ R, ∀ s t : ZMod 2 × ZMod 2,
      E s * E t = E (s.1 * t.1 + u * (s.2 * t.2), s.1 * t.2 + s.2 * t.1 + v * (s.2 * t.2)) := by
  obtain ⟨hR, h2, a, all, ha⟩ := h
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : CharP R 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [Nat.cast_two, ← one_add_one_eq_two, h2])
  let c : ZMod 2 →+* R := ZMod.castHom dvd_rfl R
  let g : ZMod 2 × ZMod 2 →+ R := AddMonoidHom.mk' (fun s => c s.1 + c s.2 * a) (by
    intro s t
    simp only [Prod.fst_add, Prod.snd_add, map_add]; ring)
  have hg : ∀ s, g s = c s.1 + c s.2 * a := fun _ => rfl
  have surj : Function.Surjective g := by
    intro x
    rcases all x with rfl | rfl | rfl | rfl
    · exact ⟨(0, 0), by simp [hg]⟩
    · exact ⟨(1, 0), by simp [hg]⟩
    · exact ⟨(0, 1), by simp [hg]⟩
    · exact ⟨(1, 1), by simp [hg, add_comm]⟩
  have bij : Function.Bijective g := (Nat.bijective_iff_surjective_and_card g).mpr
    ⟨surj, by rw [hR, Nat.card_prod, Nat.card_zmod]⟩
  refine ⟨AddEquiv.ofBijective g bij, fun s t => ?_⟩
  show g s * g t = g _
  simp only [hg, map_add, map_mul, map_natCast]
  linear_combination (c s.2 * c t.2) * ha

/-- Two rings with four elements in which `a ^ 2` has the same value are isomorphic. -/
theorem iso_of_shape {R : Type u} {R' : Type v} [Ring R] [Ring R'] {k l : ℕ} (h : Shape R k l)
    (h' : Shape R' k l) : Nonempty (R ≃+* R') := by
  let _ : CommRing R := { ‹Ring R› with mul_comm := comm_prime_sq Nat.prime_two h.1 }
  let _ : CommRing R' := { ‹Ring R'› with mul_comm := comm_prime_sq Nat.prime_two h'.1 }
  obtain ⟨E, hE⟩ := coordinates (R := R) h
  obtain ⟨E', hE'⟩ := coordinates (R := R') h'
  refine ⟨{ E.symm.trans E' with map_mul' := fun x y => ?_ }⟩
  obtain ⟨s, rfl⟩ := E.surjective x
  obtain ⟨t, rfl⟩ := E.surjective y
  show E' (E.symm (E s * E t)) = E' (E.symm (E s)) * E' (E.symm (E t))
  rw [hE, E.symm_apply_apply, E.symm_apply_apply, E.symm_apply_apply, hE']

/-! ### Step 3: the four rings -/

/-- The matrix with rows `(0, 1)` and `(1, 1)`. -/
def A : Matrix (Fin 2) (Fin 2) (ZMod 2) := !![0, 1; 1, 1]

theorem A_sq : A * A = A + 1 := by decide
theorem A_two : A + A = 0 := by decide
theorem one_two : (1 + 1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 := by decide

/-- The four matrices `0`, `1`, `A`, `A + 1`. -/
def F : Subring (Matrix (Fin 2) (Fin 2) (ZMod 2)) where
  carrier := {M | M = 0 ∨ M = 1 ∨ M = A ∨ M = A + 1}
  one_mem' := Or.inr (Or.inl rfl)
  zero_mem' := Or.inl rfl
  add_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide
  neg_mem' := by
    rintro _ (rfl | rfl | rfl | rfl) <;> simp only [Set.mem_ofPred_eq] <;> decide
  mul_mem' := by
    rintro _ _ (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_ofPred_eq] <;> decide

/-- The element `A` of `F`. -/
def α : F := ⟨A, Or.inr (Or.inr (Or.inl rfl))⟩

theorem F_all (x : F) : x = 0 ∨ x = 1 ∨ x = α ∨ x = α + 1 := by
  obtain ⟨_, rfl | rfl | rfl | rfl⟩ := x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem F_card : Nat.card F = 4 := by
  have h : (F : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      (({0, 1, A, A + 1} : Finset _) : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
    ext M
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Iff.rfl
  show Nat.card (F : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) = 4
  rw [h, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

theorem F_shape : Shape F 1 1 :=
  ⟨F_card, Subtype.ext one_two, α, F_all, by
    simp only [Nat.cast_one, one_mul]
    rw [add_comm]
    exact Subtype.ext A_sq⟩

/-- `F` is a field, since `A (A + 1) = 1`. -/
theorem F_field : IsField F := by
  have h : α * (α + 1) = 1 := Subtype.ext (by show A * (A + 1) = 1; decide)
  have hc : ∀ x y : F, x * y = y * x := comm_prime_sq Nat.prime_two F_card
  have h01 : (0 : F) ≠ 1 := fun h0 => by
    have h' : (0 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 1 := congrArg Subtype.val h0
    revert h'; decide
  refine ⟨⟨0, 1, h01⟩, hc, fun {x} hx => ?_⟩
  rcases F_all x with rfl | rfl | rfl | rfl
  · exact absurd rfl hx
  · exact ⟨1, one_mul 1⟩
  · exact ⟨α + 1, h⟩
  · exact ⟨α, by rw [hc, h]⟩

theorem pairs_shape : Shape (ZMod 2 × ZMod 2) 0 1 :=
  ⟨by rw [Nat.card_prod, Nat.card_zmod], by decide, (1, 0), by decide, by decide⟩

theorem S_all (x : S) : x = 0 ∨ x = 1 ∨ x = elt 0 1 ∨ x = elt 0 1 + 1 := by
  obtain ⟨_, x, y, rfl⟩ := x
  have bit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl
  · exact Or.inl (Subtype.ext mat_zero)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inl (Subtype.ext mat_one))
  · refine Or.inr (Or.inr (Or.inr (Subtype.ext ?_)))
    show mat 1 1 = mat 0 1 + 1
    rw [← mat_one, mat_add]; rfl

theorem S_sq : elt 0 1 * elt 0 1 = 0 := by
  have := false_addition_decides.2.2.1.2
  rwa [pow_two] at this

theorem S_two : (1 + 1 : S) = 0 := Subtype.ext one_two

theorem S_shape : Shape S 0 0 :=
  ⟨by rw [← Nat.card_congr addIso.toEquiv, Nat.card_prod, Nat.card_zmod], S_two, elt 0 1, S_all,
    by simp [S_sq]⟩

/-- In `ℤ/4` one has `1 + 1 ≠ 0`, in the other three rings `1 + 1 = 0`. -/
theorem not_four {R : Type u} [Ring R] {k l : ℕ} (h : Shape R k l) :
    ¬ Nonempty (ZMod 4 ≃+* R) := by
  rintro ⟨f⟩
  have h' : f (1 + 1) = f 0 := by rw [map_add, map_one, map_zero, h.2.1]
  exact absurd (f.injective h') (by decide)

/-- A field has no nonzero product that is zero. -/
theorem F_domain {x y : F} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨z, hz⟩ := F_field.mul_inv_cancel hn.1
  apply hn.2
  calc y = x * z * y := by rw [hz, one_mul]
    _ = z * (x * y) := by rw [F_field.mul_comm x z, mul_assoc]
    _ = 0 := by rw [h, mul_zero]

theorem S_not_F : ¬ Nonempty (S ≃+* F) := by
  rintro ⟨f⟩
  have h : f (elt 0 1) * f (elt 0 1) = 0 := by rw [← map_mul, S_sq, map_zero]
  have h0 : f (elt 0 1) = 0 := (F_domain h).elim id id
  exact false_addition_decides.2.2.1.1 ((map_eq_zero_iff f f.injective).mp h0)

theorem pairs_not_F : ¬ Nonempty ((ZMod 2 × ZMod 2) ≃+* F) := by
  rintro ⟨f⟩
  have h : f (1, 0) * f (0, 1) = 0 := by
    rw [← map_mul, show ((1, 0) * (0, 1) : ZMod 2 × ZMod 2) = 0 by decide, map_zero]
  rcases F_domain h with h | h
  · exact absurd ((map_eq_zero_iff f f.injective).mp h) (by decide)
  · exact absurd ((map_eq_zero_iff f f.injective).mp h) (by decide)

/-- Every ring with four elements is one of the four. -/
theorem classification {R : Type u} [Ring R] (hR : Nat.card R = 4) :
    Nonempty (R ≃+* ZMod 4) ∨ Nonempty (R ≃+* ZMod 2 × ZMod 2) ∨ Nonempty (R ≃+* F) ∨
      Nonempty (R ≃+* S) := by
  rcases shapes hR with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (iso_of_shape h S_shape)))
  · exact Or.inr (Or.inl (iso_of_shape h pairs_shape))
  · exact Or.inr (Or.inr (Or.inl (iso_of_shape h F_shape)))

/-! ### Step 4: exactly one left zero divisor -/

theorem left_map {R : Type u} {R' : Type v} [Ring R] [Ring R'] (f : R ≃+* R') {a : R}
    (h : IsLeftZeroDivisor a) : IsLeftZeroDivisor (f a) := by
  obtain ⟨ha, x, hx, hax⟩ := h
  exact ⟨fun h0 => ha ((map_eq_zero_iff f f.injective).mp h0), f x,
    fun h0 => hx ((map_eq_zero_iff f f.injective).mp h0), by rw [← map_mul, hax, map_zero]⟩

theorem unique_map {R : Type u} {R' : Type v} [Ring R] [Ring R'] (f : R ≃+* R')
    (h : ∃! a : R, IsLeftZeroDivisor a) : ∃! a : R', IsLeftZeroDivisor a := by
  obtain ⟨a, ha, huniq⟩ := h
  refine ⟨f a, left_map f ha, fun b hb => ?_⟩
  rw [← huniq _ (left_map f.symm hb), f.apply_symm_apply]

/-- In `ℤ/4` only `2` is a zero divisor, since `1` and `3` are units. -/
theorem four_unique : ∃! a : ZMod 4, IsLeftZeroDivisor a := by
  refine ⟨2, ⟨by decide, 2, by decide, by decide⟩, fun b hb => ?_⟩
  have h : ∀ b : ZMod 4, b = 0 ∨ b * b = 1 ∨ b = 2 := by decide
  rcases h b with h | h | h
  · exact absurd h hb.1
  · exact absurd hb (unit_not_left (isUnit_iff_exists.mpr ⟨b, h, h⟩))
  · exact h

/-- In `S` only `a` is one, since `1` and `a + 1` are units with `(a + 1) ^ 2 = 1`. -/
theorem S_unique : ∃! a : S, IsLeftZeroDivisor a := by
  have hne := false_addition_decides.2.2.1.1
  refine ⟨elt 0 1, ⟨hne, elt 0 1, hne, S_sq⟩, fun b hb => ?_⟩
  rcases S_all b with rfl | rfl | rfl | rfl
  · exact absurd rfl hb.1
  · exact absurd hb (unit_not_left isUnit_one)
  · rfl
  · have h : (elt 0 1 + 1) * (elt 0 1 + 1) = 1 := by
      calc (elt 0 1 + 1) * (elt 0 1 + 1)
          = elt 0 1 * elt 0 1 + (1 + 1) * elt 0 1 + 1 := by noncomm_ring
        _ = 1 := by rw [S_sq, S_two, zero_mul, add_zero, zero_add]
    exact absurd hb (unit_not_left (isUnit_iff_exists.mpr ⟨_, h, h⟩))

/-- Part (c). -/
theorem one_divisor (R : Type u) [Ring R] :
    (∃! a : R, IsLeftZeroDivisor a) ↔ Nonempty (R ≃+* ZMod 4) ∨ Nonempty (R ≃+* S) := by
  constructor
  · intro h
    have hn : {a : R | IsLeftZeroDivisor a}.ncard = 1 := by
      obtain ⟨a, ha, huniq⟩ := h
      exact Set.ncard_eq_one.mpr ⟨a, Set.ext fun b => ⟨huniq b, fun hb => hb ▸ ha⟩⟩
    obtain ⟨hfin, hle⟩ := few_left le_rfl hn
    have hpos : 0 < Nat.card R := Finite.card_pos
    -- rings with one, two or three elements are rings of residues
    have small : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → Nat.card R = n → Nonempty (R ≃+* ZMod n) := by
      intro n h1 h3 hc
      obtain ⟨⟨f, -⟩, -⟩ := squarefree.1 n h1 (fun q hq hd => by
        have := Nat.le_of_dvd h1 hd
        have := hq.two_le
        nlinarith) R hc
      exact ⟨f.symm⟩
    have hcard : Nat.card R = 1 ∨ Nat.card R = 2 ∨ Nat.card R = 3 ∨ Nat.card R = 4 := by omega
    rcases hcard with hc | hc | hc | hc
    · obtain ⟨f⟩ := small 1 (by norm_num) (by norm_num) hc
      obtain ⟨a, ⟨ha, -⟩, -⟩ := unique_map f h
      exact absurd (Subsingleton.elim a 0) ha
    · obtain ⟨f⟩ := small 2 (by norm_num) (by norm_num) hc
      obtain ⟨a, ⟨ha, x, hx, hax⟩, -⟩ := unique_map f h
      exfalso; revert a x; decide
    · obtain ⟨f⟩ := small 3 (by norm_num) (by norm_num) hc
      obtain ⟨a, ⟨ha, x, hx, hax⟩, -⟩ := unique_map f h
      exfalso; revert a x; decide
    · rcases classification hc with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact Or.inl ⟨f⟩
      · -- `(1, 0)` and `(0, 1)` are two zero divisors
        exfalso
        have h1 : IsLeftZeroDivisor ((1, 0) : ZMod 2 × ZMod 2) :=
          ⟨by decide, (0, 1), by decide, by decide⟩
        have h2 : IsLeftZeroDivisor ((0, 1) : ZMod 2 × ZMod 2) :=
          ⟨by decide, (1, 0), by decide, by decide⟩
        exact absurd ((unique_map f h).unique h1 h2) (by decide)
      · exfalso
        obtain ⟨a, ⟨ha, x, hx, hax⟩, -⟩ := unique_map f h
        exact (F_domain hax).elim ha hx
      · exact Or.inr ⟨f⟩
  · rintro (⟨⟨f⟩⟩ | ⟨⟨f⟩⟩)
    · exact unique_map f.symm four_unique
    · exact unique_map f.symm S_unique

/-- `x.ring.cancel.four-elements.solution`.
(a) A ring with `p ^ 2` elements, `p` a prime, is commutative; and if its characteristic is `p` and `a`
is not a multiple of `1`, the elements `k + l a` with `0 ≤ k, l < p` are different and are everything.
(b) The rings `ℤ/4`, `ℤ/2 × ℤ/2`, the field `F` and the ring `S` have four elements, no two of them are
isomorphic, and every ring with four elements is isomorphic to one of them.
(c) A ring, not assumed finite, has exactly one left zero divisor if and only if it is isomorphic to
`ℤ/4` or to `S`. -/
theorem four_elements :
    (∀ p : ℕ, p.Prime → ∀ (R : Type u) [Ring R], Nat.card R = p ^ 2 →
      (∀ x y : R, x * y = y * x) ∧
      (ringChar R = p → ∀ a : R, a ∉ Set.range (Int.cast : ℤ → R) →
        Set.InjOn (fun v : ℕ × ℕ => (v.1 : R) + v.2 * a) (Set.Iio p ×ˢ Set.Iio p) ∧
        ∀ x : R, ∃ k < p, ∃ l < p, (k : R) + l * a = x)) ∧
    ((Nat.card (ZMod 4) = 4 ∧ Nat.card (ZMod 2 × ZMod 2) = 4 ∧ Nat.card F = 4 ∧ Nat.card S = 4) ∧
      IsField F ∧
      (¬ Nonempty (ZMod 4 ≃+* ZMod 2 × ZMod 2) ∧ ¬ Nonempty (ZMod 4 ≃+* F) ∧
        ¬ Nonempty (ZMod 4 ≃+* S) ∧ ¬ Nonempty ((ZMod 2 × ZMod 2) ≃+* F) ∧
        ¬ Nonempty ((ZMod 2 × ZMod 2) ≃+* S) ∧ ¬ Nonempty (S ≃+* F)) ∧
      ∀ (R : Type u) [Ring R], Nat.card R = 4 →
        Nonempty (R ≃+* ZMod 4) ∨ Nonempty (R ≃+* ZMod 2 × ZMod 2) ∨ Nonempty (R ≃+* F) ∨
          Nonempty (R ≃+* S)) ∧
    ∀ (R : Type u) [Ring R],
      (∃! a : R, IsLeftZeroDivisor a) ↔ Nonempty (R ≃+* ZMod 4) ∨ Nonempty (R ≃+* S) :=
  ⟨fun _ hp _ _ hR => ⟨comm_prime_sq hp hR, fun hc _ ha => span hp hR hc ha⟩,
    ⟨⟨Nat.card_zmod 4, pairs_shape.1, F_card, S_shape.1⟩, F_field,
      ⟨not_four pairs_shape, not_four F_shape, not_four S_shape, pairs_not_F,
        false_addition_decides.2.2.2.1, S_not_F⟩, fun _ _ hR => classification hR⟩,
    fun R _ => one_divisor R⟩

end Arche.Lessons.Next.N1Cancel.FourElements
