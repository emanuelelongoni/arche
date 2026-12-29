import Arche.Lessons.GroupProofs.ExtensionsTransfer2.ChangeTransversal
import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! Certificates for the solutions of the exercises on the transfer (4 to 11).
`V ht g` is the transfer computed from the left transversal `t`, as in the theorem on the transfer. -/

set_option autoImplicit false

namespace Arche.Lessons.Sol.L5.B23

open Arche.Lessons.GroupProofs.ExtensionsTransfer2
open Shared ChangeTransversal Equiv

universe u v

/-! ### Exercise 4 -/

theorem V_trivial_of_perfect {G : Type*} [Group G] (hG : commutator G = ⊤) (H : Subgroup G)
    {ι : Type*} [Fintype ι] {t : ι → G} (ht : IsTransversal H t) (g : G) : V ht g = 1 := by
  have h : commutator G ≤ (MonoidHom.mk' (V ht) (V_mul ht)).ker :=
    Group.Abelianization.commutator_le_ker _
  rw [hG] at h
  exact h (Subgroup.mem_top g)

/-- The embedding of `A₄` in `A₅` as the permutations of the first four points. -/
def emb : alternatingGroup (Fin 4) →* alternatingGroup (Fin 5) :=
  (((Perm.extendDomainHom (finSuccAboveEquiv (4 : Fin 5))).comp
    (alternatingGroup (Fin 4)).subtype)).codRestrict (alternatingGroup (Fin 5)) fun x => by
      have hx : Perm.sign (x : Perm (Fin 4)) = 1 := Perm.mem_alternatingGroup.1 x.2
      rw [Perm.mem_alternatingGroup]
      exact (Perm.sign_extendDomain _ _).trans hx

theorem emb_injective : Function.Injective emb := by
  intro x y h
  apply Subtype.ext
  exact Perm.extendDomainHom_injective (finSuccAboveEquiv (4 : Fin 5)) (congrArg Subtype.val h)

theorem card_abel_A4 : Nat.card (Group.Abelianization (alternatingGroup (Fin 4))) = 3 := by
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hk := alternatingGroup.kleinFour_card_of_card_eq_four h4
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, h4]; rfl
  have := (commutator (alternatingGroup (Fin 4))).card_mul_index
  rw [← alternatingGroup.kleinFour_eq_commutator h4, hk, hA] at this
  change (commutator (alternatingGroup (Fin 4))).index = 3
  rw [← alternatingGroup.kleinFour_eq_commutator h4]
  omega

/-- x.grp.extensions.transfer.04.solution -/
theorem transfer04 :
    (∀ (G : Type u) [Group G], commutator G = ⊤ → ∀ (H : Subgroup G) (ι : Type v) [Fintype ι]
      (t : ι → G) (ht : IsTransversal H t) (g : G), V ht g = 1) ∧
    commutator (alternatingGroup (Fin 5)) = ⊤ ∧
    ∃ H : Subgroup (alternatingGroup (Fin 5)), Nonempty (alternatingGroup (Fin 4) ≃* H) ∧
      H.index = 5 ∧ Nat.card (Group.Abelianization H) = 3 ∧
      ∀ (ι : Type v) [Fintype ι] (t : ι → alternatingGroup (Fin 5)) (ht : IsTransversal H t) g,
        V ht g = 1 := by
  have h5 : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    commutator_alternatingGroup_eq_top (by simp)
  refine ⟨fun G _ hG H ι _ t ht g => V_trivial_of_perfect hG H ht g, h5, emb.range,
    ⟨MonoidHom.ofInjective emb_injective⟩, ?_, ?_, fun ι _ t ht g => V_trivial_of_perfect h5 _ ht g⟩
  · have h := emb.range.card_mul_index
    rw [← Nat.card_congr (MonoidHom.ofInjective emb_injective).toEquiv,
      nat_card_alternatingGroup, nat_card_alternatingGroup] at h
    simp [Nat.factorial] at h
    omega
  · rw [← Nat.card_congr (MonoidHom.ofInjective emb_injective).abelianizationCongr.toEquiv]
    exact card_abel_A4

/-! ### Exercise 5 -/

theorem two_transversal {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) {x : G}
    (hx : x ∉ H) : IsTransversal H ![1, x] := by
  intro y
  have key := fun a b => Subgroup.mul_mem_iff_of_index_two hH (a := a) (b := b)
  by_cases hy : y ∈ H
  · refine ⟨0, by simpa using hy, fun j hj => ?_⟩
    fin_cases j
    · rfl
    · simp [key, hy, hx] at hj
  · refine ⟨1, by simp [key, hy, hx], fun j hj => ?_⟩
    fin_cases j
    · simp [hy] at hj
    · rfl

theorem value_outside {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) {g : G}
    (hg : g ∉ H) : ∃ h : g ^ 2 ∈ H,
      V (two_transversal hH hg) g = Group.Abelianization.of ⟨g ^ 2, h⟩ := by
  have h2 : g ^ 2 ∈ H := by
    rw [pow_two, Subgroup.mul_mem_iff_of_index_two hH]
  have ht := two_transversal hH hg
  refine ⟨h2, ?_⟩
  have e0 : factor (two_transversal hH hg) g 0 = 1 :=
    (eq_of_mul_eq _ (j := 1) (h := 1) (by simp)).2
  have e1 : factor (two_transversal hH hg) g 1 = ⟨g ^ 2, h2⟩ :=
    (eq_of_mul_eq _ (j := 0) (by simp [pow_two])).2
  rw [V, Fin.prod_univ_two, e0, e1, map_one, one_mul]

theorem value_inside {G : Type*} [Group G] {H : Subgroup G} (hH : H.index = 2) {g t : G}
    (hg : g ∈ H) (ht : t ∉ H) : ∃ h : t⁻¹ * g * t ∈ H,
      V (two_transversal hH ht) g = Group.Abelianization.of (⟨g, hg⟩ * ⟨t⁻¹ * g * t, h⟩) := by
  have hn : H.Normal := Subgroup.normal_of_index_eq_two hH
  have h2 : t⁻¹ * g * t ∈ H := by simpa using hn.conj_mem g hg t⁻¹
  refine ⟨h2, ?_⟩
  have e0 : factor (two_transversal hH ht) g 0 = ⟨g, hg⟩ :=
    (eq_of_mul_eq _ (j := 0) (by simp)).2
  have e1 : factor (two_transversal hH ht) g 1 = ⟨t⁻¹ * g * t, h2⟩ :=
    (eq_of_mul_eq _ (j := 1) (by simp [mul_assoc])).2
  rw [V, Fin.prod_univ_two, e0, e1, map_mul]

def s12 : Perm (Fin 3) := swap 0 1
def r3 : Perm (Fin 3) := swap 0 1 * swap 1 2

/-- x.grp.extensions.transfer.05.solution -/
theorem transfer05 :
    (∀ (G : Type u) [Group G] (H : Subgroup G), H.index = 2 → ∀ (ι : Type v) [Fintype ι]
      (t : ι → G) (ht : IsTransversal H t),
      (∀ g ∉ H, ∃ h : g ^ 2 ∈ H, V ht g = Group.Abelianization.of ⟨g ^ 2, h⟩) ∧
      (∀ g (hg : g ∈ H), ∀ s ∉ H, ∃ h : s⁻¹ * g * s ∈ H,
        V ht g = Group.Abelianization.of (⟨g, hg⟩ * ⟨s⁻¹ * g * s, h⟩))) ∧
    (alternatingGroup (Fin 3)).index = 2 ∧ commutator (alternatingGroup (Fin 3)) = ⊥ ∧
    s12 ∉ alternatingGroup (Fin 3) ∧ r3 ∈ alternatingGroup (Fin 3) ∧
    s12⁻¹ * r3 * s12 = r3⁻¹ ∧ r3 * r3⁻¹ = 1 ∧ r3 ^ 2 = r3⁻¹ ∧ r3 ^ 2 ≠ 1 ∧
    ∃ (t : Fin 2 → Perm (Fin 3)) (ht : IsTransversal (alternatingGroup (Fin 3)) t)
      (h : r3 ^ 2 ∈ alternatingGroup (Fin 3)),
      V ht r3 = 1 ∧ V ht r3 ≠ Group.Abelianization.of ⟨r3 ^ 2, h⟩ := by
  have hidx : (alternatingGroup (Fin 3)).index = 2 := alternatingGroup.index_eq_two
  have hcomm : ∀ a b : alternatingGroup (Fin 3), a * b = b * a := by decide
  have hbot : commutator (alternatingGroup (Fin 3)) = ⊥ := by
    rw [commutator_eq_bot_iff_center_eq_top, eq_top_iff]
    intro a _
    rw [Subgroup.mem_center_iff]
    exact fun b => hcomm b a
  have hs : s12 ∉ alternatingGroup (Fin 3) := by rw [Perm.mem_alternatingGroup]; decide
  have hr : r3 ∈ alternatingGroup (Fin 3) := by rw [Perm.mem_alternatingGroup]; decide
  have hc : s12⁻¹ * r3 * s12 = r3⁻¹ := by decide
  have hsq : r3 ^ 2 = r3⁻¹ := by decide
  have hne : r3 ^ 2 ≠ 1 := by decide
  refine ⟨fun G _ H hH ι _ t ht => ⟨fun g hg => ?_, fun g hg s hs => ?_⟩, hidx, hbot, hs, hr, hc,
    mul_inv_cancel _, hsq, hne, ![1, s12], two_transversal hidx hs,
    hsq ▸ inv_mem hr, ?_⟩
  · obtain ⟨h, e⟩ := value_outside hH hg
    exact ⟨h, (independent (two_transversal hH hg) ht g).trans e⟩
  · obtain ⟨h, e⟩ := value_inside hH hg hs
    exact ⟨h, (independent (two_transversal hH hs) ht g).trans e⟩
  · obtain ⟨h, e⟩ := value_inside hidx hr hs
    have h1 : V (two_transversal hidx hs) r3 = 1 := by
      rw [e]
      have : (⟨r3, hr⟩ * ⟨s12⁻¹ * r3 * s12, h⟩ : alternatingGroup (Fin 3)) = 1 :=
        Subtype.ext (by simp [hc])
      rw [this, map_one]
    refine ⟨h1, fun hh => ?_⟩
    rw [h1] at hh
    have inj : Function.Injective (Group.Abelianization.of (G := alternatingGroup (Fin 3))) := by
      rw [← MonoidHom.ker_eq_bot_iff, Group.Abelianization.ker_of, hbot]
    have := inj (hh.symm.trans (map_one Group.Abelianization.of).symm)
    exact hne (congrArg Subtype.val this)

/-! ### Exercise 6 -/

/-- x.grp.extensions.transfer.06.solution -/
theorem transfer06 {G : Type*} [Group G] (H : Subgroup G) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι → G) (hr : ∀ x : G, ∃! i, x * (r i)⁻¹ ∈ H) (g : G) (σ : ι → ι) (h : ι → H)
    (e : ∀ i, r i * g = h i * r (σ i)) {t : κ → G} (ht : IsTransversal H t) :
    ∏ i, Group.Abelianization.of (h i) = V ht g := by
  have hs : IsTransversal H (fun i => (r i)⁻¹) := by
    intro x
    have := hr x⁻¹
    refine (existsUnique_congr fun i => ?_).1 this
    rw [inv_inv, ← inv_mem_iff]
    simp
  have hf : ∀ i, factor hs g⁻¹ i = (h i)⁻¹ := fun i => by
    refine (eq_of_mul_eq hs (j := σ i) ?_).2
    have := congrArg (·⁻¹) (e i)
    simp only [mul_inv_rev] at this
    rw [this, Subgroup.coe_inv]
  have h1 : V hs g⁻¹ = (∏ i, Group.Abelianization.of (h i))⁻¹ := by
    simp only [V, hf, map_inv, Finset.prod_inv_distrib]
  have h2 : V hs g⁻¹ = (V hs g)⁻¹ := map_inv (MonoidHom.mk' (V hs) (V_mul hs)) g
  rw [independent hs ht g]
  exact inv_injective (h1.symm.trans h2)

/-! ### Exercise 7 -/

def two : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd 2)

theorem mem_two (x : Multiplicative ℤ) : x ∈ two ↔ (2 : ℤ) ∣ x.toAdd := by
  rw [two, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · rintro ⟨k, hk⟩
    refine ⟨k, Multiplicative.toAdd.injective ?_⟩
    simp [hk, mul_comm]

theorem two_index : two.index = 2 := by
  rw [Subgroup.index_eq_two_iff]
  refine ⟨Multiplicative.ofAdd 1, fun b => ?_⟩
  simp only [mem_two, toAdd_mul, toAdd_ofAdd]
  unfold Xor
  omega

/-- x.grp.extensions.transfer.07.solution -/
theorem transfer07 :
    (∀ (G : Type u) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ →
      ∀ f : G →* Group.Abelianization H, ¬ Function.Injective f) ∧
    two ≠ ⊤ ∧ two.index = 2 ∧ Infinite (Multiplicative ℤ) ∧
    ∀ (ι : Type v) [Fintype ι] (t : ι → Multiplicative ℤ) (ht : IsTransversal two t),
      (∀ g, ∃ h : g ^ 2 ∈ two, V ht g = Group.Abelianization.of ⟨g ^ 2, h⟩) ∧
      Function.Bijective (V ht) := by
  have hne : two ≠ ⊤ := fun h => by
    have := two_index
    rw [h, Subgroup.index_top] at this
    omega
  refine ⟨fun G _ _ H hH f hf => ?_, hne, two_index, inferInstanceAs (Infinite ℤ),
    fun ι _ t ht => ?_⟩
  · have : Finite (Group.Abelianization H) := Finite.of_surjective _ Quot.mk_surjective
    have h1 : Nat.card G ≤ Nat.card (Group.Abelianization H) := Nat.card_le_card_of_injective f hf
    have h2 : Nat.card (Group.Abelianization H) ≤ Nat.card H :=
      Nat.card_le_card_of_surjective Group.Abelianization.of Quot.mk_surjective
    exact hH (Subgroup.eq_top_of_le_card H (h1.trans h2))
  · have val : ∀ g, ∃ h : g ^ 2 ∈ two, V ht g = Group.Abelianization.of ⟨g ^ 2, h⟩ := by
      intro g
      by_cases hg : g ∈ two
      · have h1 : Multiplicative.ofAdd (1 : ℤ) ∉ two := by
          rw [mem_two, toAdd_ofAdd]; omega
        obtain ⟨h, e⟩ := value_inside two_index hg h1
        refine ⟨pow_mem hg 2, ?_⟩
        rw [independent (two_transversal two_index h1) ht g, e]
        congr 1
        apply Subtype.ext
        simp [pow_two, mul_comm]
      · obtain ⟨h, e⟩ := value_outside two_index hg
        exact ⟨h, (independent (two_transversal two_index hg) ht g).trans e⟩
    refine ⟨val, fun a b hab => ?_, fun y => ?_⟩
    · obtain ⟨_, ea⟩ := val a
      obtain ⟨_, eb⟩ := val b
      rw [ea, eb] at hab
      have := congrArg Subtype.val ((Group.Abelianization.equivOfComm (H := two)).injective hab)
      have h2 := congrArg Multiplicative.toAdd this
      simp only [toAdd_pow] at h2
      apply Multiplicative.toAdd.injective
      simp only [nsmul_eq_mul] at h2
      omega
    · obtain ⟨⟨x, hx⟩, rfl⟩ := (Quot.mk_surjective : Function.Surjective
        (Group.Abelianization.of (G := two))) y
      obtain ⟨k, hk⟩ := (mem_two x).1 hx
      obtain ⟨_, e⟩ := val (Multiplicative.ofAdd k)
      refine ⟨Multiplicative.ofAdd k, e.trans (congrArg _ (Subtype.ext ?_))⟩
      apply Multiplicative.toAdd.injective
      simp [hk]

/-! ### Exercise 8 -/

/-- x.grp.extensions.transfer.08.solution -/
theorem transfer08 {G : Type*} [Group G] {H : Subgroup G} {ι : Type*} [Fintype ι] {t : ι → G}
    (ht : IsTransversal H t) (g g' : G) :
    V ht (g * g') =
      ∏ i, Group.Abelianization.of (factor ht g (idx ht g' i) * factor ht g' i) ∧
    (∏ i, Group.Abelianization.of (factor ht g (idx ht g' i) * factor ht g' i)) =
      (∏ i, Group.Abelianization.of (factor ht g (idx ht g' i))) *
        ∏ i, Group.Abelianization.of (factor ht g' i) ∧
    (∏ i, Group.Abelianization.of (factor ht g (idx ht g' i))) *
        (∏ i, Group.Abelianization.of (factor ht g' i)) =
      (∏ j, Group.Abelianization.of (factor ht g j)) * ∏ i, Group.Abelianization.of (factor ht g' i) ∧
    (∏ j, Group.Abelianization.of (factor ht g j)) * (∏ i, Group.Abelianization.of (factor ht g' i)) =
      V ht g * V ht g' ∧
    Function.Bijective (idx ht g') := by
  refine ⟨?_, ?_, ?_, rfl, (perm ht g').bijective⟩
  · simp only [V, (idx_factor_mul ht g g' _).2]
  · simp only [map_mul, Finset.prod_mul_distrib]
  · congr 1
    exact Equiv.prod_comp (perm ht g') fun j => Group.Abelianization.of (factor ht g j)

/-! ### Exercise 9 -/

/-- x.grp.extensions.transfer.09.solution -/
theorem transfer09 :
    (∀ (G : Type u) [Group G] (H : Subgroup G) (ι : Type v) [Fintype ι] (t : ι → G)
      (ht : IsTransversal H t) (g : G) (t' : ι → G) (ht' : IsTransversal H t'),
      (∀ i, (t' i : G ⧸ H) = t i) →
      ∃ k : ι → H, (∀ i, (k i : G) = (t i)⁻¹ * t' i) ∧ (∀ i, t' i = t i * k i) ∧
        (∀ i, g * t' i = g * t i * k i ∧
          g * t i * k i = t (idx ht g i) * factor ht g i * k i ∧
          t (idx ht g i) * factor ht g i * k i =
            t' (idx ht g i) * ((k (idx ht g i))⁻¹ * factor ht g i * k i : H)) ∧
        (∀ i, idx ht' g i = idx ht g i ∧
          factor ht' g i = (k (idx ht g i))⁻¹ * factor ht g i * k i) ∧
        V ht' g = (∏ i, Group.Abelianization.of (k (idx ht g i)))⁻¹ *
          (∏ i, Group.Abelianization.of (factor ht g i)) * ∏ i, Group.Abelianization.of (k i) ∧
        (∏ i, Group.Abelianization.of (k (idx ht g i))) = ∏ i, Group.Abelianization.of (k i) ∧
        V ht' g = V ht g) ∧
    (¬ ∀ (H : Subgroup (Perm (Fin 3))), H.Normal) ∧
    (⊤ : Subgroup (Perm (Fin 3))).Normal ∧
    ∃ (t t' : Fin 1 → Perm (Fin 3)) (ht : IsTransversal ⊤ t) (ht' : IsTransversal ⊤ t')
      (g : Perm (Fin 3)) (k : Fin 1 → Perm (Fin 3)),
      (∀ i, t' i = t i * k i) ∧
      ((k (idx ht g 0))⁻¹ * factor ht g 0 * k 0 : Perm (Fin 3)) ≠ factor ht g 0 ∧
      factor ht' g 0 ≠ factor ht g 0 := by
  refine ⟨fun G _ H ι _ t ht g t' ht' hc => ?_, ?_, inferInstance, ?_⟩
  · have hk : ∀ i, (t i)⁻¹ * t' i ∈ H := fun i => QuotientGroup.eq.1 (hc i).symm
    refine ⟨fun i => ⟨_, hk i⟩, fun _ => rfl, fun i => by simp, ?_⟩
    let k : ι → H := fun i => ⟨_, hk i⟩
    have ht'k : ∀ i, t' i = t i * k i := fun i => by simp [k]
    have h1 : ∀ i, g * t' i = g * t i * k i ∧
        g * t i * k i = t (idx ht g i) * factor ht g i * k i ∧
        t (idx ht g i) * factor ht g i * k i =
          t' (idx ht g i) * ((k (idx ht g i))⁻¹ * factor ht g i * k i : H) := fun i => by
      refine ⟨by rw [ht'k, mul_assoc], by rw [mul_eq ht g i], ?_⟩
      rw [ht'k]
      simp [mul_assoc]
    have h2 : ∀ i, idx ht' g i = idx ht g i ∧
        factor ht' g i = (k (idx ht g i))⁻¹ * factor ht g i * k i := fun i =>
      eq_of_mul_eq ht' (((h1 i).1.trans (h1 i).2.1).trans (h1 i).2.2)
    have hp : ∏ i, Group.Abelianization.of (k (idx ht g i)) = ∏ i, Group.Abelianization.of (k i) :=
      Equiv.prod_comp (perm ht g) fun i => Group.Abelianization.of (k i)
    refine ⟨h1, h2, ?_, hp, independent ht ht' g⟩
    simp only [V, (h2 _).2, map_mul, map_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rfl
  · intro h
    have := (h (Subgroup.zpowers (swap 0 1))).conj_mem (swap 0 1)
      (Subgroup.mem_zpowers _) (swap 1 2)
    rw [Subgroup.mem_zpowers_iff] at this
    obtain ⟨n, hn⟩ := this
    have h2 : (swap 0 1 : Perm (Fin 3)) ^ (2 : ℤ) = 1 := by decide
    rcases Int.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [zpow_mul, h2, one_zpow] at hn
      exact absurd hn (by decide)
    · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hn
      exact absurd hn (by decide)
  · have triv : ∀ x : Perm (Fin 3), IsTransversal (⊤ : Subgroup (Perm (Fin 3))) ![x] :=
      fun x y => ⟨0, Subgroup.mem_top _, fun j _ => Subsingleton.elim _ _⟩
    have hf : ∀ (x g : Perm (Fin 3)), (factor (triv x) g 0 : Perm (Fin 3)) = x⁻¹ * (g * x) := by
      intro x g
      have : idx (triv x) g 0 = 0 := Subsingleton.elim _ _
      simp [factor, this]
    refine ⟨![1], ![swap 0 1], triv 1, triv (swap 0 1), r3, fun _ => swap 0 1, ?_, ?_, ?_⟩
    · intro i; fin_cases i; simp
    · rw [hf]
      change (swap 0 1 : Perm (Fin 3))⁻¹ * (1⁻¹ * (r3 * 1)) * swap 0 1 ≠ 1⁻¹ * (r3 * 1)
      decide
    · intro h
      have := congrArg Subtype.val h
      rw [hf, hf] at this
      exact absurd this (by decide)

/-! ### Exercises 10 and 11 -/

def pa : Perm (Fin 4) := swap 0 1 * swap 2 3
def pb : Perm (Fin 4) := swap 0 2 * swap 1 3
def pc : Perm (Fin 4) := swap 0 3 * swap 1 2
def pt : Perm (Fin 4) := swap 0 1 * swap 1 2

def V4 : Subgroup (Perm (Fin 4)) where
  carrier := {x | x = 1 ∨ x = pa ∨ x = pb ∨ x = pc}
  one_mem' := Or.inl rfl
  mul_mem' {x y} hx hy := by
    have h : ∀ x y : Perm (Fin 4), (x = 1 ∨ x = pa ∨ x = pb ∨ x = pc) →
        (y = 1 ∨ y = pa ∨ y = pb ∨ y = pc) →
        x * y = 1 ∨ x * y = pa ∨ x * y = pb ∨ x * y = pc := by decide
    exact h x y hx hy
  inv_mem' {x} hx := by
    have h : ∀ x : Perm (Fin 4), (x = 1 ∨ x = pa ∨ x = pb ∨ x = pc) →
        x⁻¹ = 1 ∨ x⁻¹ = pa ∨ x⁻¹ = pb ∨ x⁻¹ = pc := by decide
    exact h x hx

instance : DecidablePred (· ∈ V4) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = pa ∨ x = pb ∨ x = pc))

instance : V4.Normal := ⟨fun x hx g => by
  have h : ∀ x g : Perm (Fin 4), x ∈ V4 → g * x * g⁻¹ ∈ V4 := by decide
  exact h x g hx⟩

abbrev A4 := alternatingGroup (Fin 4)
abbrev W : Subgroup A4 := V4.subgroupOf A4

def a : A4 := ⟨pa, Perm.mem_alternatingGroup.2 (by decide)⟩
def t : A4 := ⟨pt, Perm.mem_alternatingGroup.2 (by decide)⟩

instance : DecidablePred (· ∈ W) := fun x =>
  inferInstanceAs (Decidable ((x : Perm (Fin 4)) ∈ V4))

theorem tA : IsTransversal W ![1, t, t ^ 2] := by
  unfold IsTransversal ExistsUnique
  simp only [Subgroup.mem_subgroupOf]
  decide

theorem W_comm : ∀ x y : W, x * y = y * x := by
  have h : ∀ x y : A4, (x : Perm (Fin 4)) ∈ V4 → (y : Perm (Fin 4)) ∈ V4 → x * y = y * x := by
    decide
  intro x y
  exact Subtype.ext (h x y x.2 y.2)

/-- x.grp.extensions.transfer.10.solution -/
theorem transfer10 :
    (a : Perm (Fin 4)) ∈ V4 ∧ W.Normal ∧ (∀ i, idx tA a i = i) ∧
    a * 1 = 1 * a ∧
    pa * pt = swap 1 3 * swap 3 2 ∧ pt * pa = swap 0 2 * swap 2 3 ∧ pa * pt ≠ pt * pa ∧
    a * t = t * (t⁻¹ * a * t) ∧ (t⁻¹ * a * t : A4).1 = pb ∧ t * a = (t * a * t⁻¹) * t ∧
    (t * a * t⁻¹ : A4).1 = pc ∧ (t ^ 2)⁻¹ = t ∧ t ^ 2 = t⁻¹ ∧
    a * t ^ 2 = t ^ 2 * ((t ^ 2)⁻¹ * a * t ^ 2) ∧ (t ^ 2)⁻¹ * a * t ^ 2 = t * a * t⁻¹ ∧
    ((a * t : A4) : A4 ⧸ W) = (t : A4 ⧸ W) ∧
    (factor tA a 0).1.1 = pa ∧ (factor tA a 1).1.1 = pb ∧ (factor tA a 2).1.1 = pc ∧
    pa * pb * pc = 1 ∧ V tA a = 1 ∧
    commutator A4 = W ∧ Nat.card (Group.Abelianization A4) = 3 ∧ Nat.card W = 4 ∧
    (∀ f : A4 →* W, f = 1) ∧
    (∀ x y : W, x * y = y * x) ∧ commutator W = ⊥ ∧ pa * pc ^ 2 = pa ∧ a ≠ 1 := by
  have hWc : commutator W = ⊥ := by
    rw [commutator_def, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    exact W_comm y x
  have f0 : factor tA a 0 = ⟨a, show pa ∈ V4 by decide⟩ :=
    (eq_of_mul_eq tA (j := 0) (by simp)).2
  have f1 : factor tA a 1 = ⟨t⁻¹ * a * t, show (t⁻¹ * a * t : A4).1 ∈ V4 by decide⟩ :=
    (eq_of_mul_eq tA (j := 1) (by simp [mul_assoc])).2
  have f2 : factor tA a 2 = ⟨(t ^ 2)⁻¹ * a * t ^ 2,
      show ((t ^ 2)⁻¹ * a * t ^ 2 : A4).1 ∈ V4 by decide⟩ :=
    (eq_of_mul_eq tA (j := 2)
      (show a * t ^ 2 = t ^ 2 * ((t ^ 2)⁻¹ * a * t ^ 2) by simp [mul_assoc])).2
  have h4 : Nat.card (Fin 4) = 4 := by simp
  have hW : commutator A4 = W := by
    rw [← alternatingGroup.kleinFour_eq_commutator h4]
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rw [alternatingGroup.kleinFour, Subgroup.closure_le]
      intro x hx
      have h : ∀ x : A4, (x : Perm (Fin 4)).cycleType = {2, 2} → (x : Perm (Fin 4)) ∈ V4 := by
        decide
      exact h x hx
    · rw [alternatingGroup.kleinFour_card_of_card_eq_four h4, Nat.card_eq_fintype_card]
      exact le_of_eq (by decide)
  have hW4 : Nat.card W = 4 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hV : V tA a = 1 := by
    have e : Fin 3 ≃ Fin 3 := Equiv.refl _
    rw [V_eq_ordered tA a (Equiv.refl (Fin 3))]
    have : (List.ofFn fun k => factor tA a (Equiv.refl (Fin 3) k)).prod = 1 := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, Equiv.refl_apply,
        Fin.succ_zero_eq_one, Fin.succ_one_eq_two, mul_one, f0, f1, f2]
      apply Subtype.ext
      apply Subtype.ext
      change pa * ((t⁻¹ * a * t : A4).1 * ((t ^ 2)⁻¹ * a * t ^ 2 : A4).1) = 1
      decide
    rw [this, map_one]
  refine ⟨by decide, inferInstance, fun i => ?_, by simp, by decide, by decide, by decide,
    by simp [mul_assoc], by decide, by simp, by decide, by decide, by decide,
    by simp [mul_assoc], by decide, ?_, by rw [f0]; rfl, by rw [f1]; decide,
    by rw [f2]; decide, by decide, hV, hW, card_abel_A4, hW4, fun f => ?_,
    W_comm, hWc, by decide, by decide⟩
  · fin_cases i
    · exact (eq_of_mul_eq tA (j := 0) (h := factor tA a 0) (by simp [f0])).1
    · exact (eq_of_mul_eq tA (j := 1) (h := factor tA a 1) (by rw [f1]; simp [mul_assoc])).1
    · exact (eq_of_mul_eq tA (j := 2) (h := factor tA a 2)
        (by rw [f2]; change a * t ^ 2 = t ^ 2 * ((t ^ 2)⁻¹ * a * t ^ 2); simp [mul_assoc])).1
  · rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    decide
  · have hcomm : commutator A4 ≤ f.ker := by
      intro x hx
      have : (commutator A4) ≤ f.ker := by
        rw [commutator_def, Subgroup.commutator_le]
        intro p _ q _
        rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
        exact W_comm _ _
      exact this hx
    have hdvd1 : Nat.card f.range ∣ 4 := by
      have := Subgroup.card_subgroup_dvd_card f.range
      rwa [hW4] at this
    have hdvd2 : Nat.card f.range ∣ 3 := by
      rw [← Subgroup.index_ker, ← card_abel_A4]
      exact Subgroup.index_dvd_of_le hcomm
    have h1 : Nat.card f.range = 1 := Nat.eq_one_of_dvd_coprimes (by decide) hdvd1 hdvd2
    have := Subgroup.card_eq_one.1 h1
    exact MonoidHom.range_eq_bot_iff.1 this

/-- The six permutations fixing the last point. -/
def T : Fin 6 → Perm (Fin 4) :=
  ![1, swap 0 1, swap 0 2, swap 1 2, swap 0 1 * swap 1 2, swap 1 2 * swap 0 1]

theorem tT : IsTransversal V4 T := by
  unfold IsTransversal ExistsUnique
  decide

theorem normal_value {G : Type*} [Group G] (H : Subgroup G) [H.Normal] {n : ℕ} (s : Fin n → G)
    (hs : IsTransversal H s) (h : G) (hh : h ∈ H) :
    ∃ m : ∀ i, (s i)⁻¹ * h * s i ∈ H,
      V hs h = Group.Abelianization.of (List.ofFn fun i => (⟨(s i)⁻¹ * h * s i, m i⟩ : H)).prod := by
  have m : ∀ i, (s i)⁻¹ * h * s i ∈ H := fun i => by
    simpa using (inferInstance : H.Normal).conj_mem h hh (s i)⁻¹
  refine ⟨m, ?_⟩
  have f : ∀ i, factor hs h i = ⟨(s i)⁻¹ * h * s i, m i⟩ := fun i =>
    (eq_of_mul_eq hs (j := i) (by simp [mul_assoc])).2
  rw [V_eq_ordered hs h (Equiv.refl _)]
  simp only [Equiv.refl_apply, f]

set_option maxRecDepth 20000 in
/-- x.grp.extensions.transfer.11.solution -/
theorem transfer11 :
    (∀ (G : Type u) [Group G] (H : Subgroup G) [H.Normal] (n : ℕ) (s : Fin n → G)
      (hs : IsTransversal H s), ∀ h ∈ H, (∀ i, idx hs h i = i) ∧
      ∃ m : ∀ i, (s i)⁻¹ * h * s i ∈ H,
        V hs h = Group.Abelianization.of (List.ofFn fun i => (⟨(s i)⁻¹ * h * s i, m i⟩ : H)).prod) ∧
    V4.Normal ∧ (∀ x ∈ V4, ∀ y ∈ V4, x * y = y * x) ∧ V4.index = 6 ∧
    IsTransversal V4 T ∧ Function.Injective T ∧ (∀ s : Perm (Fin 4), s 3 = 3 ↔ ∃ i, T i = s) ∧
    (∀ h ∈ V4, h ≠ 1 → ∀ v ∈ V4, v ≠ 1 →
      (Finset.univ.filter fun i => (T i)⁻¹ * h * T i = v).card = 2) ∧
    (pa * pb * pc) ^ 2 = 1 ∧
    ∀ (ι : Type v) [Fintype ι] (s : ι → Perm (Fin 4)) (hs : IsTransversal V4 s), ∀ h ∈ V4,
      V hs h = 1 := by
  refine ⟨fun G _ H _ n s hs h hh => ⟨fun i => ?_, normal_value H s hs h hh⟩, inferInstance,
    by decide, ?_, tT, by decide, by decide, by decide, by decide, fun ι _ s hs h hh => ?_⟩
  · have m : (s i)⁻¹ * h * s i ∈ H := by
      simpa using (inferInstance : H.Normal).conj_mem h hh (s i)⁻¹
    exact (eq_of_mul_eq hs (j := i) (h := ⟨_, m⟩) (by simp [mul_assoc])).1
  · rw [← card_eq_index tT, Fintype.card_fin]
  · obtain ⟨m, e⟩ := normal_value V4 T tT h hh
    rw [independent tT hs h, e]
    have : (List.ofFn fun i => (⟨(T i)⁻¹ * h * T i, m i⟩ : V4)).prod = 1 := by
      apply Subtype.ext
      have key : ∀ h ∈ V4, (List.ofFn fun i => (T i)⁻¹ * h * T i).prod = 1 := by decide
      rw [Subgroup.val_list_prod, List.map_ofFn]
      exact key h hh
    rw [this, map_one]

end Arche.Lessons.Sol.L5.B23
