import Mathlib

/-!
Solutions of exercises 10 to 17 of the technique "check well-definedness".
-/

namespace Arche.Lessons.Sol.L8.B55

open scoped Pointwise

/-! ### Exercise 10: a left coset that is a right coset -/

/-- `x.tech.check-well-definedness.10.solution` -/
theorem left_coset_eq_right_coset {G : Type*} [Group G] (H : Subgroup G) (g k : G)
    (h : g • (H : Set G) = MulOpposite.op k • (H : Set G)) :
    g • (H : Set G) = MulOpposite.op g • (H : Set G) := by
  have hg : g ∈ MulOpposite.op k • (H : Set G) := by
    rw [← h, mem_leftCoset_iff]; simp
  rw [mem_rightCoset_iff] at hg
  rw [h]
  ext z
  rw [mem_rightCoset_iff, mem_rightCoset_iff]
  have e : z * g⁻¹ = (z * k⁻¹) * (g * k⁻¹)⁻¹ := by group
  rw [e]
  exact (H.mul_mem_cancel_right (H.inv_mem hg)).symm

/-! ### Exercise 11: the quotient of D4 by {e, r^2} -/

/-- `x.tech.check-well-definedness.11.solution` -/
theorem dihedral_quotient_klein :
    Subgroup.center (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) ∧
    ∃ _ : (Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)).Normal,
      Nat.card (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 4 ∧
      (∀ x : DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4),
        x ^ 2 = 1) ∧
      ¬ IsCyclic (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) ∧
      Nonempty (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4) ≃*
        Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) := by
  have mem : ∀ x : DihedralGroup 4,
      x ∈ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4) ↔
        x = 1 ∨ x = DihedralGroup.r 2 := by
    intro x
    rw [← mem_powers_iff_mem_zpowers, mem_powers_iff_mem_range_orderOf,
      DihedralGroup.orderOf_r]
    have : (4 / Nat.gcd 4 (2 : ZMod 4).val) = 2 := by decide
    rw [this]
    simp [Finset.range_add_one, or_comm]
  have hc : Subgroup.center (DihedralGroup 4) = Subgroup.zpowers (DihedralGroup.r 2) := by
    ext x
    rw [mem, Subgroup.mem_center_iff]
    revert x
    decide
  refine ⟨hc, ?_⟩
  have hn : (Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)).Normal := by
    rw [← hc]; infer_instance
  refine ⟨hn, ?_⟩
  have hcard : Nat.card (Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 2 := by
    rw [Nat.card_zpowers, DihedralGroup.orderOf_r]; decide
  have h4 : Nat.card
      (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 4 := by
    have := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4))
    rw [hcard, DihedralGroup.nat_card] at this
    omega
  have hsq : ∀ x : DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4),
      x ^ 2 = 1 := by
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem]
    revert g
    decide
  have hnc : ¬ IsCyclic
      (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) := by
    intro hcy
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard
      (α := DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4))
    have := orderOf_dvd_of_pow_eq_one (hsq g)
    rw [hg, h4] at this
    omega
  refine ⟨h4, hsq, hnc, ?_⟩
  have : Nontrivial
      (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have he : Monoid.exponent
      (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) = 2 := by
    have hd := Monoid.exponent_dvd_of_forall_pow_eq_one hsq
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exact absurd (Monoid.exp_eq_one_iff.mp h) (not_subsingleton _)
    · exact h
  have : IsKleinFour
      (DihedralGroup 4 ⧸ Subgroup.zpowers (DihedralGroup.r 2 : DihedralGroup 4)) :=
    ⟨h4, he⟩
  have : IsKleinFour (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    ⟨by simp, by
      rw [Monoid.exponent_prod]
      simp [Monoid.exponent_multiplicative, ZMod.exponent]⟩
  exact IsKleinFour.nonempty_mulEquiv

/-! ### Exercise 12: two decompositions of one abelian group -/

/-- In `ℤ/m`, the number of solutions of `2y = 0`. -/
theorem card_two_torsion (m : ℕ) [NeZero m] :
    Nat.card {y : ZMod m // 2 • y = 0} = if Even m then 2 else 1 := by
  have h := IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod m) 2
  rw [Nat.card_zmod] at h
  have e : Nat.card {y : ZMod m // 2 • y = 0} =
      Nat.card (nsmulAddMonoidHom 2 : ZMod m →+ ZMod m).ker := rfl
  rw [e, h]
  split_ifs with hm
  · exact Nat.gcd_eq_right (even_iff_two_dvd.mp hm)
  · exact Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hm)

theorem card_two_torsion_pi (k : ℕ) (m : Fin k → ℕ) [∀ i, NeZero (m i)] :
    Nat.card {x : (i : Fin k) → ZMod (m i) // 2 • x = 0} =
      2 ^ (Finset.univ.filter fun i => Even (m i)).card := by
  have e : {x : (i : Fin k) → ZMod (m i) // 2 • x = 0} ≃
      ((i : Fin k) → {y : ZMod (m i) // 2 • y = 0}) :=
    (Equiv.subtypeEquivRight fun x => by simp [funext_iff]).trans
      (Equiv.subtypePiEquivPi (p := fun i (y : ZMod (m i)) => 2 • y = 0))
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [card_two_torsion]
  rw [Finset.prod_ite]
  simp

/-- `x.tech.check-well-definedness.12.solution` -/
theorem decompositions_compared :
    (¬ ∀ (k l : ℕ) (m : Fin k → ℕ) (n : Fin l → ℕ), (∀ i, 2 ≤ m i) → (∀ j, 2 ≤ n j) →
      Nonempty (((i : Fin k) → ZMod (m i)) ≃+ ((j : Fin l) → ZMod (n j))) → k = l) ∧
    (addOrderOf ((1, 1) : ZMod 2 × ZMod 3) = 6 ∧ Nonempty (ZMod 6 ≃+ ZMod 2 × ZMod 3)) ∧
    (∀ (k l : ℕ) (m : Fin k → ℕ) (n : Fin l → ℕ), (∀ i, 2 ≤ m i) → (∀ j, 2 ≤ n j) →
      (((i : Fin k) → ZMod (m i)) ≃+ ((j : Fin l) → ZMod (n j))) →
        (Finset.univ.filter fun i => Even (m i)).card =
          (Finset.univ.filter fun j => Even (n j)).card) ∧
    (∀ (k : ℕ) (m : Fin k → ℕ), (∀ i, 2 ≤ m i) →
      Nat.card {x : (i : Fin k) → ZMod (m i) // 2 • x = 0} =
        2 ^ (Finset.univ.filter fun i => Even (m i)).card) ∧
    (Nonempty (ZMod 2 × ZMod 6 ≃+ ZMod 2 × ZMod 2 × ZMod 3) ∧
      Nat.card {x : ZMod 2 × ZMod 6 // 2 • x = 0} = 4) := by
  have crt : ZMod 6 ≃+ ZMod 2 × ZMod 3 :=
    (ZMod.chineseRemainder (show Nat.Coprime 2 3 by decide)).toAddEquiv
  have count : ∀ (k : ℕ) (m : Fin k → ℕ), (∀ i, 2 ≤ m i) →
      Nat.card {x : (i : Fin k) → ZMod (m i) // 2 • x = 0} =
        2 ^ (Finset.univ.filter fun i => Even (m i)).card := by
    intro k m hm
    have : ∀ i, NeZero (m i) := fun i => ⟨by have := hm i; omega⟩
    exact card_two_torsion_pi k m
  refine ⟨?_, ⟨?_, ⟨crt⟩⟩, ?_, count, ⟨?_, ?_⟩⟩
  · intro h
    have e1 : ((i : Fin 1) → ZMod (![6] i)) ≃+ ZMod 6 :=
      AddEquiv.piUnique (fun i : Fin 1 => ZMod (![6] i))
    have e2 : ((j : Fin 2) → ZMod (![2, 3] j)) ≃+ ZMod 2 × ZMod 3 :=
      { piFinTwoEquiv (fun j : Fin 2 => ZMod (![2, 3] j)) with
        map_add' := fun _ _ => rfl }
    have := h 1 2 ![6] ![2, 3] (by decide) (by decide) ⟨e1.trans (crt.trans e2.symm)⟩
    omega
  · rw [Prod.addOrderOf_mk, ZMod.addOrderOf_one, ZMod.addOrderOf_one]; decide
  · intro k l m n hm hn e
    have t : {x : (i : Fin k) → ZMod (m i) // 2 • x = 0} ≃
        {x : (j : Fin l) → ZMod (n j) // 2 • x = 0} :=
      e.toEquiv.subtypeEquiv fun x => by
        change 2 • x = 0 ↔ 2 • e x = 0
        rw [← map_nsmul, EmbeddingLike.map_eq_zero_iff]
    have := Nat.card_congr t
    rw [count k m hm, count l n hn] at this
    exact Nat.pow_right_injective le_rfl this
  · exact ⟨AddEquiv.prodCongr (AddEquiv.refl _) crt⟩
  · rw [Nat.card_eq_fintype_card]; decide

/-! ### Exercise 13: the quotient acting on an abelian normal subgroup -/

/-- `x.tech.check-well-definedness.13.solution` -/
theorem quotient_action_on_abelian_normal :
    (∀ (G : Type*) [Group G] (A : Subgroup G) [A.Normal], (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) →
      ∃ φ : G ⧸ A →* MulAut A, ∀ (g : G) (a : A),
        (φ (g : G ⧸ A) a : G) = g * a * g⁻¹) ∧
    (∃ a b : (⊤ : Subgroup (Equiv.Perm (Fin 3))), a * b ≠ b * a) ∧
    (¬ ∃ act : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3))) →
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) → (⊤ : Subgroup (Equiv.Perm (Fin 3))),
      (∀ a, act 1 a = a) ∧
      ∀ (g : Equiv.Perm (Fin 3)) (a : (⊤ : Subgroup (Equiv.Perm (Fin 3)))),
        (act (g : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) a :
          Equiv.Perm (Fin 3)) = g * a * g⁻¹) ∧
    (¬ ∃ act : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3))) →
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) → (⊤ : Subgroup (Equiv.Perm (Fin 3))),
      ∀ (g : Equiv.Perm (Fin 3)) (a : (⊤ : Subgroup (Equiv.Perm (Fin 3)))),
        (act (g : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) a :
          Equiv.Perm (Fin 3)) = g * a * g⁻¹) ∧
    (∀ (G : Type*) [Group G], (∃ a b : G, a * b ≠ b * a) → 6 ≤ ENat.card G) ∧
    Nat.card (Equiv.Perm (Fin 3)) = 6 := by
  have no : ¬ ∃ act : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3))) →
        (⊤ : Subgroup (Equiv.Perm (Fin 3))) → (⊤ : Subgroup (Equiv.Perm (Fin 3))),
      ∀ (g : Equiv.Perm (Fin 3)) (a : (⊤ : Subgroup (Equiv.Perm (Fin 3)))),
        (act (g : Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) a :
          Equiv.Perm (Fin 3)) = g * a * g⁻¹ := by
    rintro ⟨act, h⟩
    have e : ((Equiv.swap 0 1 : Equiv.Perm (Fin 3)) :
        Equiv.Perm (Fin 3) ⧸ (⊤ : Subgroup (Equiv.Perm (Fin 3)))) =
        ((1 : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) ⧸ ⊤) := by
      rw [QuotientGroup.eq]; exact Subgroup.mem_top _
    have h1 := h (Equiv.swap 0 1) ⟨finRotate 3, Subgroup.mem_top _⟩
    have h2 := h 1 ⟨finRotate 3, Subgroup.mem_top _⟩
    rw [e, h2] at h1
    exact absurd h1 (by decide)
  refine ⟨?_, ?_, fun ⟨act, _, h⟩ => no ⟨act, h⟩, no, ?_, ?_⟩
  · intro G _ A _ hA
    refine ⟨QuotientGroup.lift A (MulAut.conjNormal : G →* MulAut A) ?_, fun g a => ?_⟩
    · intro b hb
      rw [MonoidHom.mem_ker]
      ext a
      rw [MulAut.conjNormal_apply, MulAut.one_apply, hA b hb a a.2, mul_inv_cancel_right]
    · rw [QuotientGroup.lift_mk, MulAut.conjNormal_apply]
  · refine ⟨⟨Equiv.swap 0 1, Subgroup.mem_top _⟩, ⟨finRotate 3, Subgroup.mem_top _⟩, ?_⟩
    intro h
    exact absurd (congrArg Subtype.val h) (by decide)
  · intro G _ ⟨a, b, hab⟩
    cases finite_or_infinite G with
    | inr _ => simp
    | inl _ =>
      rw [ENat.card_eq_coe_natCard]
      norm_cast
      by_contra hlt
      apply hab
      have hpos : 0 < Nat.card G := Nat.card_pos
      have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → a * b = b * a := by
        intro p hp hc
        have : Fact p.Prime := ⟨hp⟩
        have : IsCyclic G := isCyclic_of_prime_card hc
        let _ : CommGroup G := IsCyclic.commGroup
        exact mul_comm a b
      have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
          Nat.card G = 5 := by omega
      rcases this with h | h | h | h | h
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp h).1
        exact Subsingleton.elim _ _
      · exact cyc 2 Nat.prime_two h
      · exact cyc 3 Nat.prime_three h
      · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        let _ : CommGroup G := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (by rw [h]; norm_num)
        exact mul_comm a b
      · exact cyc 5 (by norm_num) h
  · rw [Nat.card_perm, Nat.card_fin]; decide

/-! ### Exercises 14 and 15: sections and factor sets -/

section Sections

variable {G : Type*} [Group G] (A : Subgroup G) [A.Normal]

/-- A normalised section of `G → G/A`. -/
def IsSection (s : G ⧸ A → G) : Prop := (∀ x, (s x : G ⧸ A) = x) ∧ s 1 = 1

/-- The factor set of a section. -/
def fs (s : G ⧸ A → G) (x y : G ⧸ A) : G := s x * s y * (s (x * y))⁻¹

theorem fs_mem {s : G ⧸ A → G} (hs : IsSection A s) (x y : G ⧸ A) : fs A s x y ∈ A := by
  rw [← QuotientGroup.eq_one_iff]
  simp only [fs, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hs.1, mul_inv_cancel]

theorem exists_section : ∃ s : G ⧸ A → G, IsSection A s := by
  classical
  refine ⟨Function.update Quotient.out 1 1, fun x => ?_, Function.update_self ..⟩
  by_cases h : x = 1
  · subst h; rw [Function.update_self]; rfl
  · rw [Function.update_of_ne h]; exact QuotientGroup.out_eq' x

theorem section_mul {s c : G ⧸ A → G} (hs : IsSection A s) (hc : ∀ x, c x ∈ A) (h1 : c 1 = 1) :
    IsSection A (fun x => s x * c x) := by
  refine ⟨fun x => ?_, by simp [hs.2, h1]⟩
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (hc x), mul_one, hs.1]

theorem diff_mem {s s' : G ⧸ A → G} (hs : IsSection A s) (hs' : IsSection A s') (x : G ⧸ A) :
    (s x)⁻¹ * s' x ∈ A := by
  rw [← QuotientGroup.eq, hs.1, hs'.1]

theorem fs_mul (hA : A ≤ Subgroup.center G) (s c : G ⧸ A → G) (hc : ∀ x, c x ∈ A)
    (x y : G ⧸ A) :
    fs A (fun z => s z * c z) x y = fs A s x y * (c x * c y * (c (x * y))⁻¹) := by
  have z : ∀ a ∈ A, ∀ g : G, g * a = a * g := fun a ha =>
    Subgroup.mem_center_iff.mp (hA ha)
  have key : ∀ p q r u v w : G, u ∈ A → v ∈ A → w ∈ A →
      p * u * (q * v) * (r * w)⁻¹ = p * q * r⁻¹ * (u * v * w⁻¹) := by
    intro p q r u v w hu hv hw
    have h1 : p * u * (q * v) = p * q * (u * v) := by
      rw [mul_assoc p u, ← mul_assoc u q, ← z u hu q]; group
    have h2 : (r * w)⁻¹ = w⁻¹ * r⁻¹ := mul_inv_rev r w
    rw [h1, h2]
    have h3 : u * v * (w⁻¹ * r⁻¹) = r⁻¹ * (u * v * w⁻¹) := by
      rw [← mul_assoc]
      exact (z _ (A.mul_mem (A.mul_mem hu hv) (A.inv_mem hw)) r⁻¹).symm
    rw [mul_assoc (p * q), h3, ← mul_assoc]
  exact key _ _ _ _ _ _ (hc x) (hc y) (hc (x * y))

theorem fs_eq_iff (hA : A ≤ Subgroup.center G) (s c : G ⧸ A → G) (hc : ∀ x, c x ∈ A) :
    (∀ x y, fs A (fun z => s z * c z) x y = fs A s x y) ↔
      ∀ x y, c (x * y) = c x * c y := by
  refine forall₂_congr fun x y => ?_
  rw [fs_mul A hA s c hc, mul_eq_left, mul_inv_eq_one, eq_comm]

theorem all_fs_eq_iff (hA : A ≤ Subgroup.center G) :
    (∀ s s', IsSection A s → IsSection A s' → ∀ x y, fs A s' x y = fs A s x y) ↔
      ∀ c : G ⧸ A → G, (∀ x, c x ∈ A) → c 1 = 1 → ∀ x y, c (x * y) = c x * c y := by
  constructor
  · intro h c hc h1
    obtain ⟨s, hs⟩ := exists_section A
    exact (fs_eq_iff A hA s c hc).mp (h s _ hs (section_mul A hs hc h1))
  · intro h s s' hs hs'
    have e : s' = fun z => s z * ((s z)⁻¹ * s' z) := by
      funext z; rw [mul_inv_cancel_left]
    have hc : ∀ x, (s x)⁻¹ * s' x ∈ A := diff_mem A hs hs'
    rw [e]
    exact (fs_eq_iff A hA s _ hc).mpr (h _ hc (by rw [hs.2, hs'.2]; simp))

end Sections

/-! #### The quaternion group: `i = a 1`, `j = xa 0`, `k = xa 3`, `-1 = a 2` -/

open QuaternionGroup

abbrev Q8 := QuaternionGroup 2
abbrev Z8 : Subgroup Q8 := Subgroup.center Q8
abbrev qi : Q8 ⧸ Z8 := ((a 1 : Q8) : Q8 ⧸ Z8)
abbrev qj : Q8 ⧸ Z8 := ((xa 0 : Q8) : Q8 ⧸ Z8)
abbrev qk : Q8 ⧸ Z8 := ((xa 3 : Q8) : Q8 ⧸ Z8)

theorem mem_Z8 (g : Q8) : g ∈ Z8 ↔ g = 1 ∨ g = a 2 := by
  rw [Subgroup.mem_center_iff]; revert g; decide

theorem q8_cases (x : Q8 ⧸ Z8) : x = 1 ∨ x = qi ∨ x = qj ∨ x = qk := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  simp only [QuotientGroup.eq_one_iff, qi, qj, qk, QuotientGroup.eq, mem_Z8]
  revert g; decide

theorem q8_distinct : qi ≠ 1 ∧ qj ≠ 1 ∧ qk ≠ 1 ∧ qi ≠ qj ∧ qi ≠ qk ∧ qj ≠ qk := by
  simp only [ne_eq, qi, qj, qk, QuotientGroup.eq_one_iff, QuotientGroup.eq, mem_Z8]
  decide

theorem q8_products : qi * qi = 1 ∧ qi * qj = qk ∧ qj * qi = qk := by
  simp only [qi, qj, qk, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, QuotientGroup.eq,
    mem_Z8]
  decide

theorem q8_values (s : Q8 ⧸ Z8 → Q8) (h1 : s 1 = 1) (hi : s qi = a 1) (hj : s qj = xa 0)
    (hk : s qk = xa 3) :
    fs Z8 s qi qi = a 2 ∧ fs Z8 s qi qj = 1 ∧ fs Z8 s qj qi = a 2 := by
  obtain ⟨p1, p2, p3⟩ := q8_products
  simp only [fs, p1, p2, p3, h1, hi, hj, hk]
  decide

theorem q8_values' (s : Q8 ⧸ Z8 → Q8) (h1 : s 1 = 1) (hi : s qi = a 3) (hj : s qj = xa 0)
    (hk : s qk = xa 3) :
    fs Z8 s qi qi = a 2 ∧ fs Z8 s qi qj = a 2 ∧ fs Z8 s qj qi = 1 := by
  obtain ⟨p1, p2, p3⟩ := q8_products
  simp only [fs, p1, p2, p3, h1, hi, hj, hk]
  decide

theorem q8_section_exists (u : Q8) (hu : (u : Q8 ⧸ Z8) = qi) :
    ∃ s : Q8 ⧸ Z8 → Q8, IsSection Z8 s ∧ s qi = u ∧ s qj = xa 0 ∧ s qk = xa 3 := by
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := q8_distinct
  classical
  refine ⟨fun x => if x = qi then u else if x = qj then xa 0 else if x = qk then xa 3 else 1,
    ⟨fun x => ?_, by simp [d1.symm, d2.symm, d3.symm]⟩, by simp, by simp [d4.symm],
    by simp [d5.symm, d6.symm]⟩
  rcases q8_cases x with rfl | rfl | rfl | rfl
  · simp [d1.symm, d2.symm, d3.symm]
  · simp [hu]
  · simp [d4.symm]
  · simp [d5.symm, d6.symm]

theorem q8_two_sections :
    ∃ s s' : Q8 ⧸ Z8 → Q8, IsSection Z8 s ∧ IsSection Z8 s' ∧
      (s qi = a 1 ∧ s qj = xa 0 ∧ s qk = xa 3) ∧
      (s' qi = a 3 ∧ ∀ x, x ≠ qi → s' x = s x) ∧
      fs Z8 s qi qj = 1 ∧ fs Z8 s' qi qj = a 2 := by
  obtain ⟨s, hs, hi, hj, hk⟩ := q8_section_exists (a 1) rfl
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := q8_distinct
  have h3 : ((a 3 : Q8) : Q8 ⧸ Z8) = qi := by
    rw [qi, QuotientGroup.eq, mem_Z8]; decide
  classical
  let s' := Function.update s qi (a 3)
  have hi' : s' qi = a 3 := Function.update_self ..
  have ho : ∀ x, x ≠ qi → s' x = s x := fun x hx => Function.update_of_ne hx ..
  have hs' : IsSection Z8 s' := by
    refine ⟨fun x => ?_, by rw [ho 1 d1.symm]; exact hs.2⟩
    by_cases h : x = qi
    · rw [h, hi', h3]
    · rw [ho x h]; exact hs.1 x
  refine ⟨s, s', hs, hs', ⟨hi, hj, hk⟩, ⟨hi', ho⟩, (q8_values s hs.2 hi hj hk).2.1,
    (q8_values' s' hs'.2 hi' ?_ ?_).2.1⟩
  · rw [ho qj d4.symm, hj]
  · rw [ho qk d5.symm, hk]

/-- `x.tech.check-well-definedness.14.solution` -/
theorem q8_factor_sets :
    (Z8 = Subgroup.zpowers (a 2 : Q8) ∧ (a 1 * xa 0 : Q8) = xa 3 ∧ (a 1 * a 1 : Q8) = a 2) ∧
    ((∃ s, IsSection Z8 s ∧ s qi = a 1 ∧ s qj = xa 0 ∧ s qk = xa 3) ∧
      ∀ s, IsSection Z8 s → s qi = a 1 → s qj = xa 0 → s qk = xa 3 →
        fs Z8 s qi qi = a 2 ∧ fs Z8 s qi qj = 1 ∧ fs Z8 s qj qi = a 2) ∧
    ((∃ s, IsSection Z8 s ∧ s qi = a 3 ∧ s qj = xa 0 ∧ s qk = xa 3) ∧
      ∀ s, IsSection Z8 s → s qi = a 3 → s qj = xa 0 → s qk = xa 3 →
        fs Z8 s qi qi = a 2 ∧ fs Z8 s qi qj = a 2 ∧ fs Z8 s qj qi = 1) ∧
    (∀ s, IsSection Z8 s → fs Z8 s qi qi = a 2 ∧ fs Z8 s qi qi ≠ 1) ∧
    (¬ ∃ K : Subgroup Q8, K ⊓ Z8 = ⊥ ∧ Function.Surjective fun k : K => ((k : Q8) : Q8 ⧸ Z8)) ∧
    (¬ ∃ K : Subgroup Q8, Subgroup.IsComplement' K Z8) ∧
    (∀ g : Q8, g ∉ Z8 → orderOf g = 4) ∧
    (∀ K : Subgroup Q8, Nat.card K = 4 → K ⊓ Z8 ≠ ⊥) := by
  have z : Z8 = Subgroup.zpowers (a 2 : Q8) := by
    refine le_antisymm (fun g hg => ?_) ?_
    · rcases (mem_Z8 g).mp hg with rfl | rfl
      · exact one_mem _
      · exact Subgroup.mem_zpowers _
    · rw [Subgroup.zpowers_le, mem_Z8]; exact Or.inr rfl
  have ord : ∀ g : Q8, g ∉ Z8 → orderOf g = 4 := by
    intro g hg
    rw [mem_Z8] at hg
    have h : g ^ 2 ≠ 1 ∧ g ^ 4 = 1 := by revert g; decide
    exact orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h.1) (by simpa using h.2)
  have sq : ∀ g : Q8, (g : Q8 ⧸ Z8) = qi → g * g = a 2 := by
    intro g hg
    rw [qi, QuotientGroup.eq, mem_Z8] at hg
    revert g; decide
  have val : ∀ s, IsSection Z8 s → fs Z8 s qi qi = a 2 := by
    intro s hs
    rw [fs, q8_products.1, hs.2, inv_one, mul_one]
    exact sq _ (hs.1 qi)
  have noK : ¬ ∃ K : Subgroup Q8,
      K ⊓ Z8 = ⊥ ∧ Function.Surjective fun k : K => ((k : Q8) : Q8 ⧸ Z8) := by
    rintro ⟨K, hK, hsur⟩
    obtain ⟨⟨k, hk⟩, e⟩ := hsur qi
    have h2 : (a 2 : Q8) ∈ K ⊓ Z8 :=
      ⟨sq k e ▸ K.mul_mem hk hk, (mem_Z8 _).mpr (Or.inr rfl)⟩
    rw [hK, Subgroup.mem_bot] at h2
    exact absurd h2 (by decide)
  refine ⟨⟨z, by decide, by decide⟩, ⟨q8_section_exists (a 1) rfl, ?_⟩,
    ⟨q8_section_exists (a 3) (by rw [qi, QuotientGroup.eq, mem_Z8]; decide), ?_⟩,
    fun s hs => ⟨val s hs, by rw [val s hs]; decide⟩, noK, ?_, ord, ?_⟩
  · intro s hs hi hj hk
    exact q8_values s hs.2 hi hj hk
  · intro s hs hi hj hk
    exact q8_values' s hs.2 hi hj hk
  · rintro ⟨K, hK⟩
    refine noK ⟨K, disjoint_iff.mp hK.disjoint, fun x => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨⟨k, c⟩, e⟩ := hK.surjective g
    refine ⟨k, ?_⟩
    have e' : (k : Q8) * (c : Q8) = g := e
    change ((k : Q8) : Q8 ⧸ Z8) = (g : Q8 ⧸ Z8)
    rw [← e', QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff (c : Q8)).mpr c.2, mul_one]
  · intro K h4 hK
    have : Nontrivial K := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨k, hk⟩, hne⟩ := exists_ne (1 : K)
    have hk1 : k ≠ 1 := fun h => hne (Subtype.ext h)
    have hkz : k ∉ Z8 := fun h => hk1 (by
      have : k ∈ K ⊓ Z8 := ⟨hk, h⟩
      rwa [hK, Subgroup.mem_bot] at this)
    have sq2 : ∀ g : Q8, g ∉ Z8 → g * g = a 2 := by
      intro g hg
      rw [mem_Z8] at hg
      revert g; decide
    have h2 : (a 2 : Q8) ∈ K ⊓ Z8 :=
      ⟨sq2 k hkz ▸ K.mul_mem hk hk, (mem_Z8 _).mpr (Or.inr rfl)⟩
    rw [hK, Subgroup.mem_bot] at h2
    exact absurd h2 (by decide)

/-! #### `ℤ/4` over `{0, 2}` -/

abbrev C4 := Multiplicative (ZMod 4)
abbrev N4 : Subgroup C4 := Subgroup.zpowers (Multiplicative.ofAdd 2)

theorem mem_N4 (g : C4) : g ∈ N4 ↔ g = 1 ∨ g = Multiplicative.ofAdd 2 := by
  constructor
  · rintro ⟨n, rfl⟩
    have h2 : (Multiplicative.ofAdd (2 : ZMod 4)) ^ (2 : ℤ) = 1 := by decide
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · left; change _ ^ (2 * m) = _; rw [zpow_mul, h2, one_zpow]
    · right; change _ ^ (2 * m + 1) = _; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

abbrev q1 : C4 ⧸ N4 := ((Multiplicative.ofAdd 1 : C4) : C4 ⧸ N4)

theorem c4_cases (x : C4 ⧸ N4) : x = 1 ∨ x = q1 := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  simp only [QuotientGroup.eq_one_iff, q1, QuotientGroup.eq, mem_N4]
  revert g; decide

theorem c4_facts :
    q1 ≠ 1 ∧ q1 * q1 = 1 ∧ (∀ c ∈ N4, c * c = 1) ∧
      (∀ g : C4, (g : C4 ⧸ N4) = q1 → g * g = Multiplicative.ofAdd 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [ne_eq, q1, QuotientGroup.eq_one_iff, mem_N4]; decide
  · simp only [q1, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff, mem_N4]; decide
  · intro c hc
    rcases (mem_N4 c).mp hc with rfl | rfl <;> decide
  · intro g hg
    rw [q1, QuotientGroup.eq, mem_N4] at hg
    revert g; decide

theorem c4_all_equal (s s' : C4 ⧸ N4 → C4) (hs : IsSection N4 s) (hs' : IsSection N4 s')
    (x y : C4 ⧸ N4) : fs N4 s' x y = fs N4 s x y := by
  obtain ⟨-, h11, hsq, -⟩ := c4_facts
  refine (all_fs_eq_iff N4 (fun g _ => ?_)).mpr ?_ s s' hs hs' x y
  · exact Subgroup.mem_center_iff.mpr fun h => mul_comm h g
  · intro c hc h1 x y
    rcases c4_cases x with rfl | rfl <;> rcases c4_cases y with rfl | rfl <;>
      simp [h1, h11, hsq _ (hc q1)]

/-- `x.tech.check-well-definedness.15.solution` -/
theorem factor_set_dependence :
    (∀ (G : Type*) [Group G] (A : Subgroup G) [A.Normal], A ≤ Subgroup.center G →
      (∃ s, IsSection A s) ∧
      (∀ s, IsSection A s → ∀ x y, fs A s x y ∈ A) ∧
      (∀ s s', IsSection A s → IsSection A s' →
        ∃ c : G ⧸ A → G, (∀ x, c x ∈ A) ∧ c 1 = 1 ∧ (∀ x, s' x = s x * c x) ∧
          (∀ x y, fs A s' x y = s x * c x * (s y * c y) * ((c (x * y))⁻¹ * (s (x * y))⁻¹)) ∧
          (∀ x y, fs A s' x y = fs A s x y * (c x * c y * (c (x * y))⁻¹)) ∧
          ((∀ x y, fs A s' x y = fs A s x y) ↔ ∀ x y, c (x * y) = c x * c y)) ∧
      (∀ s c : G ⧸ A → G, IsSection A s → (∀ x, c x ∈ A) → c 1 = 1 →
        IsSection A (fun x => s x * c x)) ∧
      ((∀ s s', IsSection A s → IsSection A s' → ∀ x y, fs A s' x y = fs A s x y) ↔
        ∀ c : G ⧸ A → G, (∀ x, c x ∈ A) → c 1 = 1 → ∀ x y, c (x * y) = c x * c y)) ∧
    (∃ s s' : Q8 ⧸ Z8 → Q8, IsSection Z8 s ∧ IsSection Z8 s' ∧
      (s qi = a 1 ∧ s qj = xa 0 ∧ s qk = xa 3) ∧
      (s' qi = a 3 ∧ ∀ x, x ≠ qi → s' x = s x) ∧
      fs Z8 s qi qj = 1 ∧ fs Z8 s' qi qj = a 2 ∧ fs Z8 s' qi qj ≠ fs Z8 s qi qj) ∧
    (∃ c : Q8 ⧸ Z8 → Q8, (∀ x, c x ∈ Z8) ∧ c 1 = 1 ∧ c qi = a 2 ∧ c qj = 1 ∧ c qk = 1 ∧
      c (qi * qj) ≠ c qi * c qj) ∧
    ((∀ s s', IsSection N4 s → IsSection N4 s' → ∀ x y, fs N4 s' x y = fs N4 s x y) ∧
      (∃ s, IsSection N4 s ∧ s q1 = Multiplicative.ofAdd 1) ∧
      (∃ s, IsSection N4 s ∧ s q1 = Multiplicative.ofAdd 3) ∧
      (∀ s, IsSection N4 s → fs N4 s q1 q1 = Multiplicative.ofAdd 2 ∧
        ∀ x, fs N4 s 1 x = 1 ∧ fs N4 s x 1 = 1)) := by
  refine ⟨?_, ?_, ?_, c4_all_equal, ?_, ?_, ?_⟩
  · intro G _ A _ hA
    refine ⟨exists_section A, fun s hs => fs_mem A hs, ?_,
      fun s c hs hc h1 => section_mul A hs hc h1, all_fs_eq_iff A hA⟩
    intro s s' hs hs'
    have hc : ∀ x, (s x)⁻¹ * s' x ∈ A := diff_mem A hs hs'
    have e : s' = fun z => s z * ((s z)⁻¹ * s' z) := by
      funext z; rw [mul_inv_cancel_left]
    refine ⟨fun x => (s x)⁻¹ * s' x, hc, by simp [hs.2, hs'.2],
      fun x => (mul_inv_cancel_left _ _).symm, ?_, ?_, ?_⟩
    · intro x y
      simp only [fs]
      group
    · intro x y
      conv_lhs => rw [e]
      exact fs_mul A hA s _ hc x y
    · have := fs_eq_iff A hA s _ hc
      rwa [← e] at this
  · obtain ⟨s, s', hs, hs', h1, h2, h3, h4⟩ := q8_two_sections
    exact ⟨s, s', hs, hs', h1, h2, h3, h4, by rw [h3, h4]; decide⟩
  · obtain ⟨d1, d2, d3, d4, d5, d6⟩ := q8_distinct
    classical
    let c : Q8 ⧸ Z8 → Q8 := fun x => if x = qi then a 2 else 1
    have ci : c qi = a 2 := ite_eq_left rfl
    have co : ∀ x, x ≠ qi → c x = 1 := fun x h => ite_eq_right h
    refine ⟨c, fun x => ?_, co 1 d1.symm, ci, co _ d4.symm, co _ d5.symm, ?_⟩
    · rw [mem_Z8]
      by_cases h : x = qi
      · right; rw [h, ci]
      · exact Or.inl (co x h)
    · rw [q8_products.2.1, co _ d5.symm, ci, co _ d4.symm]; decide
  all_goals obtain ⟨h1, h11, -, h2⟩ := c4_facts
  case refine_6 =>
    intro s hs
    refine ⟨?_, fun x => ?_⟩
    · rw [fs, h11, hs.2, inv_one, mul_one]
      exact h2 _ (hs.1 q1)
    · simp [fs, hs.2]
  all_goals
    classical
    have key : ∀ u : C4, (u : C4 ⧸ N4) = q1 → ∃ s, IsSection N4 s ∧ s q1 = u := by
      intro u hu
      refine ⟨fun x => if x = q1 then u else 1, ⟨fun x => ?_, ite_eq_right h1.symm⟩, ite_eq_left rfl⟩
      rcases c4_cases x with rfl | rfl
      · simp [h1.symm]
      · simp [hu]
    apply key
    first
      | rfl
      | (rw [q1, QuotientGroup.eq, mem_N4]; decide)

/-! ### Exercise 16: what is the same at all points of an orbit -/

open MulAction

section Orbit

variable {G X : Type*} [Group G] [MulAction G X]

theorem stab_mem_conj (g : G) (x : X) (k : G) :
    k ∈ stabilizer G (g • x) ↔ g⁻¹ * k * g ∈ stabilizer G x := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

theorem stab_smul (g : G) (x : X) :
    stabilizer G (g • x) = (stabilizer G x).map (MulAut.conj g).toMonoidHom :=
  stabilizer_smul_eq_stabilizer_map_conj g x

theorem core_eq (x : X) : (stabilizer G x).normalCore = ⨅ z : orbit G x, stabilizer G (z : X) := by
  ext k
  rw [Subgroup.mem_iInf]
  constructor
  · rintro h ⟨_, g, rfl⟩
    change k ∈ stabilizer G (g • x)
    rw [stab_mem_conj]
    simpa using h g⁻¹
  · intro h b
    have := h ⟨b⁻¹ • x, mem_orbit _ _⟩
    change k ∈ stabilizer G (b⁻¹ • x) at this
    rw [stab_mem_conj] at this
    simpa using this

theorem core_eq_ker (x : X) :
    (stabilizer G x).normalCore = (toPermHom G (orbit G x)).ker := by
  rw [core_eq]
  ext k
  rw [Subgroup.mem_iInf, MonoidHom.mem_ker, Equiv.ext_iff]
  refine forall_congr' fun z => ?_
  rw [mem_stabilizer_iff, Subtype.ext_iff]
  rfl

/-- The fixed points in the orbit of `x` of the stabiliser of `x`. -/
abbrev Fx (G : Type*) {X : Type*} [Group G] [MulAction G X] (x : X) : Type _ :=
  {z : X // z ∈ orbit G x ∧ ∀ k ∈ stabilizer G x, k • z = z}

theorem card_fx_le [Finite G] (g : G) (x : X) : Nat.card (Fx G x) ≤ Nat.card (Fx G (g • x)) := by
  have : Finite (orbit G (g • x)) := (Set.finite_range _).to_subtype
  have : Finite (Fx G (g • x)) :=
    Finite.of_injective (fun z : Fx G (g • x) => (⟨z.1, z.2.1⟩ : orbit G (g • x)))
      fun a b h => Subtype.ext (congrArg Subtype.val h :)
  refine Nat.card_le_card_of_injective (fun z => ⟨g • z.1, ?_, ?_⟩) ?_
  · rw [orbit_smul]; exact mem_orbit_of_mem_orbit g z.2.1
  · intro k hk
    rw [stab_mem_conj] at hk
    have := z.2.2 _ hk
    rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this
  · intro a b h
    exact Subtype.ext (smul_left_cancel g (congrArg Subtype.val h))

theorem card_fx [Finite G] (g : G) (x : X) : Nat.card (Fx G (g • x)) = Nat.card (Fx G x) := by
  refine le_antisymm ?_ (card_fx_le g x)
  have := card_fx_le g⁻¹ (g • x)
  rwa [inv_smul_smul] at this

theorem fixes_iff [Finite G] (x : X) (k : G) :
    (∀ h ∈ stabilizer G x, h • (k • x) = k • x) ↔
      k ∈ Subgroup.normalizer (stabilizer G x : Set G) := by
  have e : (∀ h ∈ stabilizer G x, h • (k • x) = k • x) ↔
      stabilizer G x ≤ stabilizer G (k • x) := Iff.rfl
  have c : Nat.card (stabilizer G (k • x)) = Nat.card (stabilizer G x) := by
    rw [stab_smul]
    exact Subgroup.card_map_of_injective (MulAut.conj k).injective
  rw [e, ← inv_mem_iff, Subgroup.mem_normalizer_iff]
  constructor
  · intro h
    have eq : stabilizer G x = stabilizer G (k • x) := Subgroup.eq_of_le_of_card_ge h c.le
    intro m
    rw [inv_inv, ← stab_mem_conj k x m, ← eq]
  · intro h m hm
    rw [stab_mem_conj]
    have := (h m).mp hm
    rwa [inv_inv] at this

theorem card_fx_index [Finite G] (x : X) :
    Nat.card (Fx G x) =
      (stabilizer G x).relIndex (Subgroup.normalizer (stabilizer G x : Set G)) := by
  let N : Subgroup G := Subgroup.normalizer (stabilizer G x : Set G)
  let S : Subgroup N := (stabilizer G x).subgroupOf N
  have f : ∀ n : N, ∀ h ∈ stabilizer G x, h • ((n : G) • x) = (n : G) • x :=
    fun n => (fixes_iff x (n : G)).mpr n.2
  let φ : N ⧸ S → Fx G x := Quotient.lift
    (fun n : N => ⟨(n : G) • x, mem_orbit _ _, f n⟩) (fun m n h => by
      have h' := QuotientGroup.leftRel_apply.mp h
      change _ ∈ (stabilizer G x).subgroupOf N at h'
      rw [Subgroup.mem_subgroupOf, mem_stabilizer_iff] at h'
      apply Subtype.ext
      change (m : G) • x = (n : G) • x
      rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_eq_iff] at h'
      exact h'.symm)
  have bij : Function.Bijective φ := by
    constructor
    · intro a b
      induction a using Quotient.inductionOn with
      | h m =>
        induction b using Quotient.inductionOn with
        | h n =>
          intro h
          apply Quotient.sound
          apply QuotientGroup.leftRel_apply.mpr
          change _ ∈ (stabilizer G x).subgroupOf N
          rw [Subgroup.mem_subgroupOf, mem_stabilizer_iff, Subgroup.coe_mul,
            Subgroup.coe_inv, mul_smul, inv_smul_eq_iff]
          exact (congrArg Subtype.val h).symm
    · rintro ⟨z, ⟨k, rfl⟩, hz⟩
      exact ⟨QuotientGroup.mk ⟨k, (fixes_iff x k).mp hz⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ bij)]
  rfl

theorem normalizer_smul (g : G) (x : X) :
    Subgroup.normalizer (stabilizer G (g • x) : Set G) =
      (Subgroup.normalizer (stabilizer G x : Set G)).map (MulAut.conj g).toMonoidHom := by
  rw [stab_smul]
  exact (Subgroup.map_equiv_normalizer_eq (stabilizer G x) (MulAut.conj g)).symm

theorem card_orbits (g : G) (x : X) :
    Nat.card (orbitRel.Quotient (stabilizer G (g • x)) (orbit G (g • x))) =
      Nat.card (orbitRel.Quotient (stabilizer G x) (orbit G x)) := by
  symm
  have eo : orbit G (g • x) = orbit G x := orbit_smul g x
  let e : orbit G x ≃ orbit G (g • x) :=
    (MulAction.toPerm g : Equiv.Perm X).subtypeEquiv fun z => by
      rw [eo]
      change z ∈ orbit G x ↔ g • z ∈ orbit G x
      constructor
      · exact mem_orbit_of_mem_orbit g
      · intro h
        have := mem_orbit_of_mem_orbit g⁻¹ h
        rwa [inv_smul_smul] at this
  refine Nat.card_congr (Quotient.congr e fun z w => ?_)
  change z ∈ orbit (stabilizer G x) w ↔ e z ∈ orbit (stabilizer G (g • x)) (e w)
  constructor
  · rintro ⟨⟨k, hk⟩, rfl⟩
    refine ⟨⟨g * k * g⁻¹, ?_⟩, ?_⟩
    · rw [stab_mem_conj]
      simpa [mul_assoc] using hk
    · apply Subtype.ext
      change (g * k * g⁻¹) • (g • (w : X)) = g • (k • (w : X))
      rw [mul_smul, mul_smul, inv_smul_smul]
  · rintro ⟨⟨m, hm⟩, h⟩
    rw [stab_mem_conj] at hm
    refine ⟨⟨g⁻¹ * m * g, hm⟩, ?_⟩
    apply Subtype.ext
    have h' : m • (g • (w : X)) = g • (z : X) := congrArg Subtype.val h
    change (g⁻¹ * m * g) • (w : X) = z
    rw [mul_smul, mul_smul, h', inv_smul_smul]

end Orbit

/-- `x.tech.check-well-definedness.16.solution`, the general claims -/
theorem orbit_invariants (G X : Type*) [Group G] [Finite G] [MulAction G X] (x y : X)
    (hy : y ∈ orbit G x) :
    (∃ g : G, stabilizer G y = (stabilizer G x).map (MulAut.conj g).toMonoidHom) ∧
    (Set.range (fun z : orbit G x => stabilizer G (z : X)) =
      Set.range fun g : G => (stabilizer G x).map (MulAut.conj g).toMonoidHom) ∧
    (Nat.card (stabilizer G y) = Nat.card (stabilizer G x) ∧
      Nat.card (stabilizer G x) = Nat.card G / Nat.card (orbit G x)) ∧
    (Nat.card (Fx G y) = Nat.card (Fx G x) ∧
      Nat.card (Fx G x) =
        (stabilizer G x).relIndex (Subgroup.normalizer (stabilizer G x : Set G))) ∧
    ((stabilizer G y).normalCore = (stabilizer G x).normalCore ∧
      (stabilizer G x).normalCore.Normal ∧ (stabilizer G x).normalCore ≤ stabilizer G x ∧
      (∀ N : Subgroup G, N.Normal → N ≤ stabilizer G x → N ≤ (stabilizer G x).normalCore) ∧
      (stabilizer G x).normalCore = ⨅ g : G, (stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
      (stabilizer G x).normalCore = ⨅ z : orbit G x, stabilizer G (z : X) ∧
      (stabilizer G x).normalCore = (toPermHom G (orbit G x)).ker) ∧
    (((stabilizer G y).Normal ↔ (stabilizer G x).Normal) ∧
      Nat.card (orbitRel.Quotient (stabilizer G y) (orbit G y)) =
        Nat.card (orbitRel.Quotient (stabilizer G x) (orbit G x)) ∧
      (∃ g : G, stabilizer G y = (stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
        Subgroup.normalizer (stabilizer G y : Set G) =
          (Subgroup.normalizer (stabilizer G x : Set G)).map (MulAut.conj g).toMonoidHom) ∧
      Nat.card (Subgroup.normalizer (stabilizer G y : Set G)) =
        Nat.card (Subgroup.normalizer (stabilizer G x : Set G)) ∧
      ((stabilizer G x).Normal → Subgroup.normalizer (stabilizer G x : Set G) = ⊤ ∧
        Subgroup.normalizer (stabilizer G y : Set G) = ⊤)) := by
  obtain ⟨g, rfl⟩ := hy
  change (∃ h : G, stabilizer G (g • x) = _) ∧ _
  have hcore : (stabilizer G (g • x)).normalCore = (stabilizer G x).normalCore := by
    rw [core_eq, core_eq, orbit_smul]
  have nn : (stabilizer G (g • x)).Normal ↔ (stabilizer G x).Normal := by
    have imp : ∀ (h : G) (z : X), (stabilizer G z).Normal → stabilizer G (h • z) = stabilizer G z := by
      intro h z hz
      ext k
      rw [stab_mem_conj]
      constructor
      · intro m
        have := hz.conj_mem _ m h
        simpa [mul_assoc] using this
      · intro m
        have := hz.conj_mem _ m h⁻¹
        simpa using this
    constructor
    · intro h
      have e := imp g⁻¹ (g • x) h
      rw [inv_smul_smul] at e
      rwa [e]
    · intro h
      rwa [imp g x h]
  refine ⟨⟨g, stab_smul g x⟩, ?_, ⟨?_, ?_⟩, ⟨card_fx g x, card_fx_index x⟩,
    ⟨hcore, inferInstance, Subgroup.normalCore_le _,
      fun N _ h => Subgroup.normal_le_normalCore.mpr h, ?_, core_eq x, core_eq_ker x⟩,
    nn, card_orbits g x, ⟨g, stab_smul g x, normalizer_smul g x⟩, ?_, ?_⟩
  · ext H
    constructor
    · rintro ⟨⟨_, h, rfl⟩, rfl⟩
      exact ⟨h, (stab_smul h x).symm⟩
    · rintro ⟨h, rfl⟩
      exact ⟨⟨h • x, mem_orbit _ _⟩, stab_smul h x⟩
  · rw [stab_smul]
    exact Subgroup.card_map_of_injective (MulAut.conj g).injective
  · have h := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
    rw [Nat.card_prod] at h
    have : Finite (orbit G x) := (Set.finite_range _).to_subtype
    have : Nonempty (orbit G x) := ⟨⟨x, mem_orbit_self x⟩⟩
    rw [← h, Nat.mul_div_cancel_left _ Nat.card_pos]
  · rw [core_eq]
    refine le_antisymm (le_iInf fun h => ?_) (le_iInf fun z => ?_)
    · rw [← stab_smul]
      exact iInf_le (fun z : orbit G x => stabilizer G (z : X)) ⟨h • x, mem_orbit _ _⟩
    · obtain ⟨_, h, rfl⟩ := z
      exact (iInf_le _ h).trans (stab_smul h x).ge
  · rw [normalizer_smul]
    exact Subgroup.card_map_of_injective (MulAut.conj g).injective
  · intro h
    have := nn.mpr h
    exact ⟨Subgroup.normalizer_eq_top_iff.mpr h, Subgroup.normalizer_eq_top_iff.mpr this⟩

/-- `x.tech.check-well-definedness.16.solution` -/
theorem orbit_solution :
    (∀ (G X : Type*) [Group G] [Finite G] [MulAction G X] (x y : X), y ∈ orbit G x →
      (∃ g : G, stabilizer G y = (stabilizer G x).map (MulAut.conj g).toMonoidHom) ∧
      (Set.range (fun z : orbit G x => stabilizer G (z : X)) =
        Set.range fun g : G => (stabilizer G x).map (MulAut.conj g).toMonoidHom) ∧
      (Nat.card (stabilizer G y) = Nat.card (stabilizer G x) ∧
        Nat.card (stabilizer G x) = Nat.card G / Nat.card (orbit G x)) ∧
      (Nat.card (Fx G y) = Nat.card (Fx G x) ∧
        Nat.card (Fx G x) =
          (stabilizer G x).relIndex (Subgroup.normalizer (stabilizer G x : Set G))) ∧
      ((stabilizer G y).normalCore = (stabilizer G x).normalCore ∧
        (stabilizer G x).normalCore.Normal ∧ (stabilizer G x).normalCore ≤ stabilizer G x ∧
        (∀ N : Subgroup G, N.Normal → N ≤ stabilizer G x → N ≤ (stabilizer G x).normalCore) ∧
        (stabilizer G x).normalCore = ⨅ g : G, (stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
        (stabilizer G x).normalCore = ⨅ z : orbit G x, stabilizer G (z : X) ∧
        (stabilizer G x).normalCore = (toPermHom G (orbit G x)).ker) ∧
      (((stabilizer G y).Normal ↔ (stabilizer G x).Normal) ∧
        Nat.card (orbitRel.Quotient (stabilizer G y) (orbit G y)) =
          Nat.card (orbitRel.Quotient (stabilizer G x) (orbit G x)) ∧
        (∃ g : G, stabilizer G y = (stabilizer G x).map (MulAut.conj g).toMonoidHom ∧
          Subgroup.normalizer (stabilizer G y : Set G) =
            (Subgroup.normalizer (stabilizer G x : Set G)).map (MulAut.conj g).toMonoidHom) ∧
        Nat.card (Subgroup.normalizer (stabilizer G y : Set G)) =
          Nat.card (Subgroup.normalizer (stabilizer G x : Set G)) ∧
        ((stabilizer G x).Normal → Subgroup.normalizer (stabilizer G x : Set G) = ⊤ ∧
          Subgroup.normalizer (stabilizer G y : Set G) = ⊤))) ∧
    ((∀ x y : Fin 3, y ∈ orbit (Equiv.Perm (Fin 3)) x) ∧
      stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ≠ stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) ∧
      (∀ x : Fin 3, Subgroup.normalizer ((stabilizer (Equiv.Perm (Fin 3)) x : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) =
        stabilizer (Equiv.Perm (Fin 3)) x) ∧
      Subgroup.normalizer ((stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) ≠
        Subgroup.normalizer ((stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3)))) ∧
    (let s : Finset (Fin 4) := {0, 1};
      (∀ t : Finset (Fin 4), t ∈ orbit (Equiv.Perm (Fin 4)) s ↔ t.card = 2) ∧
      Nat.card {t : Finset (Fin 4) // t.card = 2} = 6 ∧
      Nat.card (stabilizer (Equiv.Perm (Fin 4)) s) = 4 ∧
      (∀ t : Finset (Fin 4), (t ∈ orbit (Equiv.Perm (Fin 4)) s ∧
        ∀ k ∈ stabilizer (Equiv.Perm (Fin 4)) s, k • t = t) ↔ t = {0, 1} ∨ t = {2, 3}) ∧
      Nat.card (Subgroup.normalizer ((stabilizer (Equiv.Perm (Fin 4)) s : Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4)))) = 8 ∧
      (stabilizer (Equiv.Perm (Fin 4)) s).normalCore = ⊥) := by
  have mem3 : ∀ (x : Fin 3) (g : Equiv.Perm (Fin 3)),
      g ∈ stabilizer (Equiv.Perm (Fin 3)) x ↔ g x = x := fun _ _ => Iff.rfl
  have n3 : ∀ x : Fin 3, Subgroup.normalizer ((stabilizer (Equiv.Perm (Fin 3)) x : Subgroup (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) =
      stabilizer (Equiv.Perm (Fin 3)) x := by
    intro x
    ext g
    rw [Subgroup.mem_normalizer_iff]
    simp only [mem3]
    revert x g
    decide
  have ne3 : stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) ≠
      stabilizer (Equiv.Perm (Fin 3)) (1 : Fin 3) := by
    intro h
    have : Equiv.swap (1 : Fin 3) 2 ∈ stabilizer (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
      rw [mem3]; decide
    rw [h, mem3] at this
    exact absurd this (by decide)
  refine ⟨fun G X _ _ _ x y hy => orbit_invariants G X x y hy,
    ⟨fun x y => ⟨Equiv.swap x y, Equiv.swap_apply_left x y⟩, ne3, n3,
      by rw [n3, n3]; exact ne3⟩, ?_⟩
  intro s
  have mem4 : ∀ g : Equiv.Perm (Fin 4),
      g ∈ stabilizer (Equiv.Perm (Fin 4)) s ↔ g • s = s := fun _ => Iff.rfl
  have orb : ∀ t : Finset (Fin 4), t ∈ orbit (Equiv.Perm (Fin 4)) s ↔ t.card = 2 := by
    intro t
    change (∃ g : Equiv.Perm (Fin 4), g • s = t) ↔ t.card = 2
    revert t
    decide
  refine ⟨orb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr (Equiv.subtypeEquivRight mem4), Nat.card_eq_fintype_card]
    decide
  · intro t
    rw [orb]
    simp only [mem4]
    revert t
    decide
  · have : ∀ g : Equiv.Perm (Fin 4),
        g ∈ Subgroup.normalizer ((stabilizer (Equiv.Perm (Fin 4)) s : Subgroup (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) ↔
          ∀ h : Equiv.Perm (Fin 4), h • s = s ↔ (g * h * g⁻¹) • s = s := fun g => by
      rw [Subgroup.mem_normalizer_iff]; rfl
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_eq_fintype_card]
    decide
  · rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    have h : ∀ b : Equiv.Perm (Fin 4), (b * g * b⁻¹) • s = s := hg
    clear hg
    revert h
    revert g
    decide

/-! ### Exercise 17: a cyclic central quotient -/

/-- `x.tech.check-well-definedness.17.solution` -/
theorem abelian_of_cyclic_central_quotient {G : Type*} [Group G] (g : G)
    (hg : ∀ x : G ⧸ Subgroup.center G, x ∈ Subgroup.zpowers (g : G ⧸ Subgroup.center G)) :
    ∀ x y : G, x * y = y * x := by
  intro x y
  have : IsCyclic (G ⧸ Subgroup.center G) := ⟨⟨_, hg⟩⟩
  let _ : CommGroup G := commGroupOfCyclicCenterQuotient (QuotientGroup.mk' (Subgroup.center G))
    (by rw [QuotientGroup.ker_mk'])
  exact mul_comm x y

end Arche.Lessons.Sol.L8.B55
