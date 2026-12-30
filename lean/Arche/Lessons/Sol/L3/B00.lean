import Mathlib

/-!
# Worked solutions: classes and subgroups (batch B00)
-/

namespace Arche.Lessons.Sol.L3.B00

/-! ### Exercise 08 -/

/-- The class of `x` under conjugation by the elements of `N`. -/
def classIn {G : Type*} [Group G] (N : Subgroup G) (x : G) : Set G :=
  {z | ∃ n ∈ N, n * x * n⁻¹ = z}

lemma image_classIn {G : Type*} [Group G] (N : Subgroup G) (x g : G) :
    (fun z => g * z * g⁻¹) '' classIn N x =
      classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹) := by
  ext w
  constructor
  · rintro ⟨z, ⟨n, hn, rfl⟩, rfl⟩
    refine ⟨g * n * g⁻¹, ⟨n, hn, by simp⟩, ?_⟩
    group
  · rintro ⟨m, ⟨n, hn, rfl⟩, rfl⟩
    refine ⟨n * x * n⁻¹, ⟨n, hn, rfl⟩, ?_⟩
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]
    group

/-- The missing step (2) and step (3). -/
lemma missing_step {G : Type*} [Group G] (N : Subgroup G) [N.Normal] (x g : G) :
    (fun z => g * z * g⁻¹) '' classIn N x = classIn N (g * x * g⁻¹) ∧
    Set.BijOn (fun z => g * z * g⁻¹) (classIn N x) (classIn N (g * x * g⁻¹)) ∧
    Cardinal.mk (classIn N x) = Cardinal.mk (classIn N (g * x * g⁻¹)) := by
  have hN : N.map (MulAut.conj g).toMonoidHom = N := by
    apply le_antisymm
    · rintro _ ⟨n, hn, rfl⟩
      exact (inferInstance : N.Normal).conj_mem n hn g
    · intro n hn
      refine ⟨g⁻¹ * n * g, ?_, ?_⟩
      · simpa using (inferInstance : N.Normal).conj_mem n hn g⁻¹
      · simp [mul_assoc]
  have himg := image_classIn N x g
  rw [hN] at himg
  have hinj : Function.Injective (fun z : G => g * z * g⁻¹) := fun a b h =>
    mul_left_cancel (mul_right_cancel h)
  refine ⟨himg, ?_, ?_⟩
  · rw [← himg]; exact hinj.injOn.bijOn_image
  · rw [← himg]; exact (Cardinal.mk_image_eq hinj).symm

/-- Without normality the image is the class of `g x g⁻¹` in `g N g⁻¹`, which need not be a
class of `N`. -/
lemma without_normality :
    (∀ (G : Type) [Group G] (N : Subgroup G) (x g : G),
      (fun z => g * z * g⁻¹) '' classIn N x =
        classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹)) ∧
    ∃ (N : Subgroup (Equiv.Perm (Fin 3))) (x g : Equiv.Perm (Fin 3)), x ∈ N ∧
      ∀ z ∈ N, classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹) ≠ classIn N z := by
  refine ⟨fun G _ N x g => image_classIn N x g, ?_⟩
  set x : Equiv.Perm (Fin 3) := Equiv.swap 0 1 with hx
  set g : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2 with hg
  refine ⟨Subgroup.zpowers x, x, g, Subgroup.mem_zpowers x, ?_⟩
  intro z hz h
  have h1 : g * x * g⁻¹ ∈ classIn ((Subgroup.zpowers x).map (MulAut.conj g).toMonoidHom)
      (g * x * g⁻¹) := ⟨1, one_mem _, by simp⟩
  rw [h] at h1
  obtain ⟨n, hn, e⟩ := h1
  have h2 : g * x * g⁻¹ ∈ Subgroup.zpowers x := e ▸ mul_mem (mul_mem hn hz) (inv_mem hn)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 h2
  have h3 : Commute (g * x * g⁻¹) x := hk ▸ (Commute.refl x).zpow_left k
  have h4 : ¬ (g * x * g⁻¹) * x = x * (g * x * g⁻¹) := by rw [hx, hg]; decide
  exact h4 h3.eq

/-- Without normality the first half fails as well: an element of the class of `x` need not be
carried into the class of `g x g⁻¹`. Here `N` is the stabiliser of the point `3` in `S_4`. -/
lemma first_half_needs_normality :
    ∃ (N : Subgroup (Equiv.Perm (Fin 4))) (x g z : Equiv.Perm (Fin 4)), x ∈ N ∧
      z ∈ classIn N x ∧ g * z * g⁻¹ ∉ classIn N (g * x * g⁻¹) := by
  have e : ∀ a b c : Fin 4, a ≠ c → b ≠ c → Equiv.swap a b c = c :=
    fun a b c h h' => Equiv.swap_apply_of_ne_of_ne h.symm h'.symm
  refine ⟨MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4), Equiv.swap 0 1, Equiv.swap 2 3,
    Equiv.swap 0 2, e 0 1 3 (by decide) (by decide),
    ⟨Equiv.swap 1 2, e 1 2 3 (by decide) (by decide), by decide⟩, ?_⟩
  rintro ⟨n, hn, h⟩
  have hn3 : n 3 = 3 := hn
  have hx : (Equiv.swap 2 3 * Equiv.swap 0 1 * (Equiv.swap 2 3)⁻¹ : Equiv.Perm (Fin 4)) =
      Equiv.swap 0 1 := by decide
  have key : ∀ m : Equiv.Perm (Fin 4), m 3 = 3 →
      m * Equiv.swap 0 1 * m⁻¹ ≠ Equiv.swap 2 3 * Equiv.swap 0 2 * (Equiv.swap 2 3)⁻¹ := by
    decide
  rw [hx] at h
  exact key n hn3 h

/-- x.grp.actions.classes-and-subgroups.08.solution: for normal `N` the map `z ↦ g z g⁻¹` carries
the class of `x` in `N` bijectively onto that of `g x g⁻¹`; without normality it carries it onto a
class in `g N g⁻¹`, which need not be a class of `N`, and the first half can fail. -/
theorem solution_08 :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (x g : G),
      (fun z => g * z * g⁻¹) '' classIn N x = classIn N (g * x * g⁻¹) ∧
      Set.BijOn (fun z => g * z * g⁻¹) (classIn N x) (classIn N (g * x * g⁻¹)) ∧
      Cardinal.mk (classIn N x) = Cardinal.mk (classIn N (g * x * g⁻¹))) ∧
    (∀ (G : Type) [Group G] (N : Subgroup G) (x g : G),
      (fun z => g * z * g⁻¹) '' classIn N x =
        classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹)) ∧
    (∃ (N : Subgroup (Equiv.Perm (Fin 3))) (x g : Equiv.Perm (Fin 3)), x ∈ N ∧
      ∀ z ∈ N, classIn (N.map (MulAut.conj g).toMonoidHom) (g * x * g⁻¹) ≠ classIn N z) ∧
    (∃ (N : Subgroup (Equiv.Perm (Fin 4))) (x g z : Equiv.Perm (Fin 4)), x ∈ N ∧
      z ∈ classIn N x ∧ g * z * g⁻¹ ∉ classIn N (g * x * g⁻¹)) :=
  ⟨fun _ _ N _ x g => missing_step N x g, without_normality.1, without_normality.2,
    first_half_needs_normality⟩

/-! ### Exercise 20 -/

abbrev S3 := Equiv.Perm (Fin 3)

/-- The class of `x` in `S_3`, as a finite set. -/
def cl (x : S3) : Finset S3 := Finset.univ.image fun g => g * x * g⁻¹

lemma card_class (x : S3) : Nat.card (conjugatesOf x) = (cl x).card := by
  have : conjugatesOf x = (cl x : Set S3) := by
    ext y
    show IsConj x y ↔ _
    simp [cl, isConj_iff]
  rw [this]
  exact Nat.card_eq_finsetCard _

/-- The argument for a group of order `p ^ n`. -/
lemma pgroup_argument {G : Type*} [Group G] (p n : ℕ) (hp : p.Prime) (hn : 1 ≤ n)
    (hG : Nat.card G = p ^ n) :
    (∀ K ∈ ConjClasses.noncenter G, ∃ t, 1 ≤ t ∧ Nat.card K.carrier = p ^ t) ∧
    p ∣ ∑ᶠ K ∈ ConjClasses.noncenter G, Nat.card K.carrier ∧
    p ∣ Nat.card (Subgroup.center G) ∧ p ≤ Nat.card (Subgroup.center G) ∧
    Subgroup.center G ≠ ⊥ := by
  have : Finite G := Nat.finite_of_card_ne_zero (by rw [hG]; exact (pow_pos hp.pos n).ne')
  have hsize : ∀ K ∈ ConjClasses.noncenter G, ∃ t, 1 ≤ t ∧ Nat.card K.carrier = p ^ t := by
    intro K hK
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective K
    have hdvd : Nat.card (ConjClasses.mk x).carrier ∣ p ^ n := by
      rw [Nat.card_coe_set_eq, ← ConjAct.orbit_eq_carrier_conjClasses,
        ← MulAction.index_stabilizer, ← hG]
      exact Subgroup.index_dvd_card _
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow hp).1 hdvd
    refine ⟨t, ?_, ht⟩
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · exfalso
      have h1 : 1 < (ConjClasses.mk x).carrier.ncard :=
        (Set.one_lt_ncard (Set.toFinite _)).2 hK
      rw [← Nat.card_coe_set_eq, ht, h0, pow_zero] at h1
      exact lt_irrefl _ h1
    · exact h0
  have hs : p ∣ ∑ᶠ K ∈ ConjClasses.noncenter G, Nat.card K.carrier := by
    refine finsum_mem_induction (fun m => p ∣ m) (dvd_zero p) (fun _ _ => dvd_add) ?_
    intro K hK
    obtain ⟨t, ht, e⟩ := hsize K hK
    rw [e]
    exact dvd_pow_self p (by omega)
  have heq := Group.nat_card_center_add_sum_card_noncenter_eq_card G
  have hz : p ∣ Nat.card (Subgroup.center G) := by
    refine (Nat.dvd_add_left hs).1 ?_
    rw [heq, hG]
    exact dvd_pow_self p (by omega)
  have hle : p ≤ Nat.card (Subgroup.center G) := Nat.le_of_dvd Nat.card_pos hz
  refine ⟨hsize, hs, hz, hle, fun h => ?_⟩
  rw [h, Subgroup.card_bot] at hle
  exact absurd hp.one_lt (not_lt.2 hle)

/-- x.grp.actions.classes-and-subgroups.20.solution: steps (1) and (2) are true for `S_3`, step (3)
is false, (4) and (5) follow from what precedes them, the class equation is `6 = 1 + 2 + 3`, the
centre is trivial, and the argument is valid for groups of order `p ^ n` with `n ≥ 1`. -/
theorem solution_20 :
    -- (1)
    (6 = Nat.card (Subgroup.center S3) +
      ∑ᶠ K ∈ ConjClasses.noncenter S3, Nat.card K.carrier) ∧
    -- (2)
    (∀ x : S3, Nat.card (conjugatesOf x) ∣ 6 ∧
      (1 < Nat.card (conjugatesOf x) → Nat.card (conjugatesOf x) = 2 ∨
        Nat.card (conjugatesOf x) = 3 ∨ Nat.card (conjugatesOf x) = 6)) ∧
    -- (3) is false: the transpositions
    (conjugatesOf (Equiv.swap 0 1 : S3) =
        {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} ∧
      Nat.card (conjugatesOf (Equiv.swap 0 1 : S3)) = 3 ∧
      ¬ (∀ x : S3, 1 < Nat.card (conjugatesOf x) → 2 ∣ Nat.card (conjugatesOf x)) ∧
      ¬ 2 ∣ ∑ᶠ K ∈ ConjClasses.noncenter S3, Nat.card K.carrier) ∧
    -- (4) and (5) as inferences
    (∀ s z : ℕ, 2 ∣ s → z = 6 - s → 2 ∣ z) ∧
    (∀ (G : Type*) [Group G], 2 ∣ Nat.card (Subgroup.center G) →
      1 ≤ Nat.card (Subgroup.center G) →
      2 ≤ Nat.card (Subgroup.center G) ∧ Subgroup.center G ≠ ⊥) ∧
    -- the class equation and the centre
    ((Finset.univ.image cl).val.map Finset.card = {1, 2, 3} ∧ Subgroup.center S3 = ⊥) ∧
    -- groups of prime power order
    (∀ (G : Type*) [Group G] (p n : ℕ), p.Prime → 1 ≤ n → Nat.card G = p ^ n →
      (∀ K ∈ ConjClasses.noncenter G, ∃ t, 1 ≤ t ∧ Nat.card K.carrier = p ^ t) ∧
      p ∣ ∑ᶠ K ∈ ConjClasses.noncenter G, Nat.card K.carrier ∧
      p ∣ Nat.card (Subgroup.center G) ∧ p ≤ Nat.card (Subgroup.center G) ∧
      Subgroup.center G ≠ ⊥) := by
  have h6 : Nat.card S3 = 6 := by
    rw [Nat.card_eq_fintype_card]; rfl
  have hcenter : Subgroup.center S3 = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    have key : ∀ z : S3, (∀ g : S3, g * z = z * g) → z = 1 := by decide
    exact Subgroup.mem_bot.2 (key z (Subgroup.mem_center_iff.1 hz))
  have heq : 6 = Nat.card (Subgroup.center S3) +
      ∑ᶠ K ∈ ConjClasses.noncenter S3, Nat.card K.carrier := by
    rw [Group.nat_card_center_add_sum_card_noncenter_eq_card, h6]
  have hsize : ∀ x : S3, (cl x).card = 1 ∨ (cl x).card = 2 ∨ (cl x).card = 3 := by decide
  have hswap : Nat.card (conjugatesOf (Equiv.swap 0 1 : S3)) = 3 := by
    rw [card_class]; decide
  refine ⟨heq, ?_, ⟨?_, hswap, ?_, ?_⟩, ?_, ?_, ⟨by decide, hcenter⟩, ?_⟩
  · intro x
    rw [card_class]
    rcases hsize x with h | h | h <;> rw [h] <;> decide
  · have : cl (Equiv.swap 0 1) = {Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by decide
    ext y
    show IsConj (Equiv.swap 0 1 : S3) y ↔ _
    have hy : IsConj (Equiv.swap 0 1 : S3) y ↔ y ∈ cl (Equiv.swap 0 1) := by
      simp [cl, isConj_iff]
    rw [hy, this]
    simp
  · intro h
    have := h (Equiv.swap 0 1) (by rw [hswap]; decide)
    rw [hswap] at this
    exact absurd this (by decide)
  · rw [hcenter, Subgroup.card_bot] at heq
    omega
  · intro s z hs hz
    omega
  · intro G _ h2 h1
    have h : 2 ≤ Nat.card (Subgroup.center G) := by omega
    refine ⟨h, fun e => ?_⟩
    rw [e, Subgroup.card_bot] at h
    omega
  · intro G _ p n hp hn hG
    exact pgroup_argument p n hp hn hG

end Arche.Lessons.Sol.L3.B00
