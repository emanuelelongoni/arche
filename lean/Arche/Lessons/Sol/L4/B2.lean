import Mathlib

/-!
Certificates for eight worked solutions on finite abelian groups (batch B2).
-/

namespace Arche.Lessons.Sol.L4.B2

open Subgroup

section Complements

variable {A : Type*} [CommGroup A]

/-- The homomorphism `k ↦ φ k * k`, whose range is `K_φ`. -/
def graph {H K : Subgroup A} (φ : K →* H) : K →* A := (H.subtype.comp φ) * K.subtype

theorem graph_apply {H K : Subgroup A} (φ : K →* H) (k : K) :
    graph φ k = (φ k : A) * (k : A) := rfl

theorem isCompl'_of (H L : Subgroup A) (h1 : ∀ x : A, x ∈ H → x ∈ L → x = 1)
    (h2 : ∀ a : A, ∃ h ∈ H, ∃ l ∈ L, h * l = a) : IsComplement' H L := by
  apply isComplement'_of_disjoint_and_mul_eq_univ
  · rw [disjoint_def]
    intro x hx hx'
    exact h1 x hx hx'
  · apply Set.eq_univ_of_forall
    intro a
    obtain ⟨h, hh, l, hl, e⟩ := h2 a
    exact ⟨h, hh, l, hl, e⟩

theorem one_of_both {H K : Subgroup A} (hc : IsComplement' H K) {x : A} (h : x ∈ H) (k : x ∈ K) :
    x = 1 := by
  have := hc.disjoint
  rw [disjoint_def] at this
  exact this h k

theorem decomp {H K : Subgroup A} (hc : IsComplement' H K) (a : A) :
    ∃ h ∈ H, ∃ k ∈ K, h * k = a := by
  obtain ⟨⟨h, k⟩, e⟩ := hc.surjective a
  exact ⟨h, h.2, k, k.2, e⟩

/-- Part (a): each `K_φ` is a complement of `H`. -/
theorem graph_complement {H K : Subgroup A} (hc : IsComplement' H K) (φ : K →* H) :
    IsComplement' H (graph φ).range := by
  apply isCompl'_of
  · rintro x hx ⟨k, rfl⟩
    rw [graph_apply] at hx ⊢
    have hk : (k : A) ∈ H := (mul_mem_cancel_left (φ k).2).1 hx
    have : k = 1 := Subtype.ext (one_of_both hc hk k.2)
    simp [this]
  · intro a
    obtain ⟨h, hh, k, hk, e⟩ := decomp hc a
    refine ⟨h * (φ ⟨k, hk⟩ : A)⁻¹, H.mul_mem hh (H.inv_mem (φ ⟨k, hk⟩).2), _,
      ⟨⟨k, hk⟩, rfl⟩, ?_⟩
    rw [graph_apply, ← e]
    change h * (φ ⟨k, hk⟩ : A)⁻¹ * ((φ ⟨k, hk⟩ : A) * k) = h * k
    group

/-- `K_φ` determines `φ`. -/
theorem graph_injective {H K : Subgroup A} (hc : IsComplement' H K) (φ ψ : K →* H)
    (e : (graph φ).range = (graph ψ).range) : φ = ψ := by
  ext k
  have : graph φ k ∈ (graph ψ).range := e ▸ ⟨k, rfl⟩
  obtain ⟨k', hk'⟩ := this
  rw [graph_apply, graph_apply] at hk'
  have h1 : (k' : A) * (k : A)⁻¹ = (φ k : A) * (ψ k' : A)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, mul_comm, ← mul_assoc, mul_comm (k : A), ← hk']
    rw [mul_comm (ψ k' : A), mul_inv_cancel_right]
  have h2 : (k' : A) * (k : A)⁻¹ = 1 := by
    refine one_of_both hc ?_ (K.mul_mem k'.2 (K.inv_mem k.2))
    rw [h1]
    exact H.mul_mem (φ k).2 (H.inv_mem (ψ k').2)
  have h3 : k' = k := Subtype.ext (mul_inv_eq_one.1 h2)
  subst h3
  exact (mul_right_cancel hk').symm

/-- Every complement of `H` is some `K_φ`. -/
theorem graph_surjective {H K : Subgroup A} (hc : IsComplement' H K) (L : Subgroup A)
    (hL : IsComplement' H L) : ∃ φ : K →* H, (graph φ).range = L := by
  have ex : ∀ k : K, ∃ h : H, (h : A) * (k : A) ∈ L := by
    intro k
    obtain ⟨h, hh, l, hl, e⟩ := decomp hL (k : A)
    refine ⟨⟨h⁻¹, H.inv_mem hh⟩, ?_⟩
    change h⁻¹ * (k : A) ∈ L
    rw [← e, inv_mul_cancel_left]
    exact hl
  have uniq : ∀ (k : K) (h h' : H), (h : A) * (k : A) ∈ L → (h' : A) * (k : A) ∈ L → h = h' := by
    intro k h h' m m'
    have : (h : A) * (h' : A)⁻¹ ∈ L := by
      have e : (h : A) * (k : A) * ((h' : A) * (k : A))⁻¹ = (h : A) * (h' : A)⁻¹ := by
        rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, mul_one]
      exact e ▸ L.mul_mem m (L.inv_mem m')
    have := one_of_both hL (H.mul_mem h.2 (H.inv_mem h'.2)) this
    exact Subtype.ext (mul_inv_eq_one.1 this)
  choose f hf using ex
  let φ : K →* H := MonoidHom.mk' f (by
    intro a b
    apply uniq (a * b) _ _ (hf (a * b))
    have := L.mul_mem (hf a) (hf b)
    rwa [mul_mul_mul_comm] at this)
  refine ⟨φ, ?_⟩
  apply le_antisymm
  · rintro x ⟨k, rfl⟩
    exact hf k
  · intro l hl
    obtain ⟨h, hh, k, hk, e⟩ := decomp hc l
    have : (⟨h, hh⟩ : H) = f ⟨k, hk⟩ := by
      apply uniq ⟨k, hk⟩ _ _ _ (hf _)
      change h * k ∈ L
      rw [e]; exact hl
    refine ⟨⟨k, hk⟩, ?_⟩
    change (f ⟨k, hk⟩ : A) * k = l
    rw [← this]
    exact e

theorem card_complements {H K : Subgroup A} (hc : IsComplement' H K) :
    Nat.card {L : Subgroup A // IsComplement' H L} = Nat.card (K →* H) := by
  symm
  refine Nat.card_eq_of_bijective (fun φ => ⟨(graph φ).range, graph_complement hc φ⟩) ⟨?_, ?_⟩
  · intro φ ψ e
    exact graph_injective hc φ ψ (Subtype.ext_iff.1 e)
  · rintro ⟨L, hL⟩
    obtain ⟨φ, e⟩ := graph_surjective hc L hL
    exact ⟨φ, Subtype.ext e⟩

/-- Homomorphisms out of a cyclic group into a cyclic group are counted by a gcd. -/
theorem card_hom_cyclic (X Y : Type*) [CommGroup X] [CommGroup Y] [Finite X] [Finite Y]
    [IsCyclic X] [IsCyclic Y] : Nat.card (Y →* X) = (Nat.card X).gcd (Nat.card Y) := by
  rw [← IsCyclic.card_powMonoidHom_ker X (Nat.card Y)]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Y)
  have ho : orderOf g = Nat.card Y := orderOf_eq_card_of_forall_mem_zpowers hg
  refine Nat.card_eq_of_bijective (fun f : Y →* X =>
    (⟨f g, by
      rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow, pow_card_eq_one', map_one]⟩ :
      (powMonoidHom (Nat.card Y) : X →* X).ker)) ⟨?_, ?_⟩
  · intro f f' e
    exact (MonoidHom.eq_iff_eq_on_generator hg f f').2 (Subtype.ext_iff.1 e)
  · rintro ⟨z, hz⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply] at hz
    have hd : orderOf z ∣ orderOf g := ho ▸ orderOf_dvd_of_pow_eq_one hz
    refine ⟨monoidHomOfForallMemZpowers hg hd, Subtype.ext ?_⟩
    exact monoidHomOfForallMemZpowers_apply_gen hg hd

/-- Part (b): the count in `C_{p^a} × C_{p^b}`. -/
theorem count_two_cyclic [Finite A] (p a b : ℕ) (x y : A)
    (hx : orderOf x = p ^ a) (hy : orderOf y = p ^ b)
    (hc : IsComplement' (zpowers x) (zpowers y)) :
    Nat.card {L : Subgroup A // IsComplement' (zpowers x) L} = p ^ min a b := by
  rw [card_complements hc, card_hom_cyclic, Nat.card_zpowers, Nat.card_zpowers, hx, hy]
  rcases le_total a b with h | h
  · rw [min_eq_left h, Nat.gcd_eq_left (pow_dvd_pow p h)]
  · rw [min_eq_right h, Nat.gcd_eq_right (pow_dvd_pow p h)]

/-- Part (c): for an element of largest order, the number of complements is the index. -/
theorem count_largest [Finite A] (u : A) (hu : ∀ g : A, orderOf g ≤ orderOf u) :
    Nat.card {L : Subgroup A // IsComplement' (zpowers u) L} = (zpowers u).index := by
  classical
  have hexp : Monoid.exponent A = orderOf u := by
    have hex : Monoid.ExponentExists A := Monoid.ExponentExists.of_finite
    obtain ⟨g, hg⟩ := Monoid.exists_orderOf_eq_exponent hex
    exact le_antisymm (hg ▸ hu g)
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (Monoid.exponent_ne_zero.2 hex))
        (Monoid.order_dvd_exponent u))
  set n := orderOf u with hn
  have : NeZero n := ⟨(orderOf_pos u).ne'⟩
  have : NeZero (Monoid.exponent A) := by rw [hexp]; infer_instance
  have hpow : ∀ a : A, a ^ n = 1 := fun a => hexp ▸ Monoid.pow_exponent_eq_one a
  have hcR : Nat.card (rootsOfUnity n ℂ) = n := Complex.card_rootsOfUnity n
  have hcU : Nat.card (zpowers u) = n := Nat.card_zpowers u
  let e : zpowers u ≃* rootsOfUnity n ℂ := mulEquivOfCyclicCardEq (hcU.trans hcR.symm)
  have mem : ∀ (G : Type _) [CommGroup G], (∀ g : G, g ^ n = 1) → ∀ (f : G →* ℂˣ) (g : G),
      f g ∈ rootsOfUnity n ℂ := by
    intro G _ h f g
    rw [mem_rootsOfUnity, ← map_pow, h, map_one]
  obtain ⟨χ, hχ⟩ := MonoidHom.domRestrict_surjective ℂ (zpowers u)
    ((rootsOfUnity n ℂ).subtype.comp e.toMonoidHom)
  let r : A →* zpowers u :=
    e.symm.toMonoidHom.comp (χ.codRestrict (rootsOfUnity n ℂ) (mem A hpow χ))
  have hr : ∀ h : zpowers u, r h = h := by
    intro h
    have : χ.codRestrict (rootsOfUnity n ℂ) (mem A hpow χ) h = e h := by
      apply Subtype.ext
      exact DFunLike.congr_fun hχ h
    change e.symm _ = h
    rw [this, e.symm_apply_apply]
  have hc : IsComplement' (zpowers u) r.ker := by
    apply isCompl'_of
    · intro x hx hk
      have := hr ⟨x, hx⟩
      rw [MonoidHom.mem_ker.1 hk] at this
      exact (Subtype.ext_iff.1 this).symm
    · intro a
      refine ⟨r a, (r a).2, (r a : A)⁻¹ * a, ?_, by rw [mul_inv_cancel_left]⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hr, inv_mul_cancel]
  rw [card_complements hc, hc.symm.index_eq_card]
  have hX : ∀ g : r.ker, g ^ n = 1 := fun g => Subtype.ext (hpow g)
  have : NeZero (Monoid.exponent r.ker) :=
    ⟨Monoid.exponent_ne_zero.2 Monoid.ExponentExists.of_finite⟩
  have h1 : Nat.card (r.ker →* zpowers u) = Nat.card (r.ker →* rootsOfUnity n ℂ) :=
    Nat.card_congr e.monoidHomCongrRightEquiv
  have h2 : Nat.card (r.ker →* rootsOfUnity n ℂ) = Nat.card (r.ker →* ℂˣ) := by
    refine Nat.card_eq_of_bijective (fun f => (rootsOfUnity n ℂ).subtype.comp f) ⟨?_, ?_⟩
    · intro f f' h
      ext g : 2
      exact DFunLike.congr_fun h g
    · intro f
      exact ⟨f.codRestrict (rootsOfUnity n ℂ) (mem r.ker hX f), by ext; rfl⟩
  rw [h1, h2]
  exact Nat.card_congr (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity r.ker ℂ).some.toEquiv

end Complements

/-- x.grp.abelian.p-groups.16.solution -/
theorem p_groups_16 :
    (∀ (A : Type*) [CommGroup A] [Finite A] (H K : Subgroup A), IsComplement' H K →
      (∀ φ : K →* H, ∃ L : Subgroup A, IsComplement' H L ∧
        (L : Set A) = Set.range fun k : K => (φ k : A) * (k : A)) ∧
      (∀ L : Subgroup A, IsComplement' H L →
        ∃! φ : K →* H, (L : Set A) = Set.range fun k : K => (φ k : A) * (k : A))) ∧
    (∀ (A : Type*) [CommGroup A] [Finite A] (p a b : ℕ), p.Prime → ∀ x y : A,
      orderOf x = p ^ a → orderOf y = p ^ b → IsComplement' (zpowers x) (zpowers y) →
      Nat.card {L : Subgroup A // IsComplement' (zpowers x) L} = p ^ min a b) ∧
    (∀ (A : Type*) [CommGroup A] [Finite A] (u : A), (∀ g : A, orderOf g ≤ orderOf u) →
      Nat.card {L : Subgroup A // IsComplement' (zpowers u) L} = (zpowers u).index) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ H K hc
    refine ⟨fun φ => ⟨(graph φ).range, graph_complement hc φ, rfl⟩, fun L hL => ?_⟩
    obtain ⟨φ, e⟩ := graph_surjective hc L hL
    refine ⟨φ, by rw [← e]; rfl, fun ψ hψ => ?_⟩
    have : (graph ψ).range = L := SetLike.coe_injective (by rw [hψ]; rfl)
    exact graph_injective hc ψ φ (this.trans e.symm)
  · intro A _ _ p a b _ x y hx hy hc
    exact count_two_cyclic p a b x y hx hy hc
  · intro A _ _ u hu
    exact count_largest u hu

/-- Step 1 of the odd case. -/
theorem step_one (p : ℕ) (hp : p.Prime) (hodd : Odd p) (j : ℕ) :
    ∃ t : ℕ, (1 + p) ^ p ^ j = 1 + p ^ (j + 1) * t ∧ ¬ p ∣ t := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : 1 < (1 + p) ^ p ^ j :=
    Nat.one_lt_pow (pow_ne_zero _ hp.ne_zero) (by have := hp.two_le; omega)
  have hv : multiplicity p ((1 + p) ^ p ^ j - 1 ^ p ^ j) = j + 1 := by
    have h3 : ¬ p ∣ 1 + p := by
      rw [Nat.dvd_add_self_right]
      exact hp.not_dvd_one
    rw [Nat.multiplicity_pow_sub_pow (x := 1 + p) (y := 1) hodd (by have := hp.two_le; omega)
      (by simp) h3 (pow_ne_zero _ hp.ne_zero)]
    rw [Nat.add_sub_cancel_left, Nat.multiplicity_self hp.one_lt, multiplicity_pow_self_of_prime hp.prime]
    omega
  rw [one_pow] at hv
  have hd : p ^ (j + 1) ∣ (1 + p) ^ p ^ j - 1 := hv ▸ pow_multiplicity_dvd _ _
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, by omega, fun ⟨s, hs⟩ => ?_⟩
  have h2 : p ^ (j + 2) ∣ (1 + p) ^ p ^ j - 1 := ⟨s, by rw [ht, hs]; ring⟩
  have := (multiplicity_dvd_iff_le (by omega)).1 h2
  omega

theorem two_step (j : ℕ) (hj : 1 ≤ j) :
    ∃ t : ℕ, 3 ^ 2 ^ j = 1 + 2 ^ (j + 2) * t ∧ Odd t := by
  have h1 : 1 < 3 ^ 2 ^ j := Nat.one_lt_pow (pow_ne_zero _ two_ne_zero) (by omega)
  have hv : multiplicity 2 (3 ^ 2 ^ j - 1) = j + 2 := by
    have := Nat.multiplicity_pow_two_sub_pow (x := 3) (y := 1) (n := 2 ^ j) (by omega) (by decide)
      (by decide) (pow_ne_zero _ two_ne_zero) ((Nat.even_pow).2 ⟨even_two, by omega⟩)
    have h4 : multiplicity 2 (3 + 1) = 2 := by
      rw [show 3 + 1 = 2 ^ 2 from rfl, multiplicity_pow_self_of_prime Nat.prime_two.prime]
    have h2 : multiplicity 2 (3 - 1) = 1 := by
      rw [show 3 - 1 = 2 from rfl, Nat.multiplicity_self one_lt_two]
    rw [h4, h2, multiplicity_pow_self_of_prime Nat.prime_two.prime, one_pow] at this
    omega
  have hd : 2 ^ (j + 2) ∣ 3 ^ 2 ^ j - 1 := hv ▸ pow_multiplicity_dvd _ _
  obtain ⟨t, ht⟩ := hd
  refine ⟨t, by omega, ?_⟩
  rw [← Nat.not_even_iff_odd]
  rintro ⟨s, hs⟩
  have h2 : 2 ^ (j + 3) ∣ 3 ^ 2 ^ j - 1 := ⟨s, by rw [ht, hs]; ring⟩
  have := (multiplicity_dvd_iff_le (by omega)).1 h2
  omega

theorem three_pow_eq_one (k j : ℕ) (hj : 1 ≤ j) :
    (3 : ZMod (2 ^ k)) ^ 2 ^ j = 1 ↔ k ≤ j + 2 := by
  obtain ⟨t, ht, hodd⟩ := two_step j hj
  have h : (3 : ZMod (2 ^ k)) ^ 2 ^ j = 1 + ((2 ^ (j + 2) * t : ℕ) : ZMod (2 ^ k)) := by
    have := congrArg (fun n : ℕ => (n : ZMod (2 ^ k))) ht
    simpa using this
  rw [h, add_eq_left, ZMod.natCast_eq_zero_iff]
  constructor
  · intro hd
    have hc : Nat.Coprime (2 ^ k) t := Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hodd)
    exact (Nat.pow_dvd_pow_iff_le_right one_lt_two).1 (hc.dvd_of_dvd_mul_right hd)
  · intro hk
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 hk) t

theorem order_three (k : ℕ) (hk : 3 ≤ k) : orderOf (3 : ZMod (2 ^ k)) = 2 ^ (k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk4
  · exact orderOf_eq_prime (p := 2) (by decide) (by decide)
  · have : k - 2 = (k - 3) + 1 := by omega
    rw [this]
    apply orderOf_eq_prime_pow
    · rw [three_pow_eq_one k (k - 3) (by omega)]; omega
    · rw [← this, three_pow_eq_one k (k - 2) (by omega)]; omega

/-- x.grp.abelian.p-groups.17.solution -/
theorem p_groups_17 :
    (∀ p k : ℕ, p.Prime → Odd p → 1 ≤ k →
      (∀ j : ℕ, ∃ t : ℕ, (1 + p) ^ p ^ j = 1 + p ^ (j + 1) * t ∧ ¬ p ∣ t) ∧
      orderOf (1 + p : ZMod (p ^ k)) = p ^ (k - 1) ∧
      (∃ g : (ZMod (p ^ k))ˣ, orderOf g = p - 1) ∧
      IsCyclic (ZMod (p ^ k))ˣ) ∧
    ¬ 2 ^ 3 ∣ 2 ^ (2 * (0 + 1)) ∧
    (3 ^ 2 = 1 + 2 ^ 3 ∧ ¬ ∃ t : ℕ, Odd t ∧ 3 ^ 2 = 1 + 2 ^ 2 * t) ∧
    (∀ j : ℕ, 1 ≤ j → ∃ t : ℕ, 3 ^ 2 ^ j = 1 + 2 ^ (j + 2) * t ∧ Odd t) ∧
    (∀ k : ℕ, 3 ≤ k → (3 : ZMod (2 ^ k)) ^ 2 ^ (k - 2) = 1 ∧
      orderOf (3 : ZMod (2 ^ k)) = 2 ^ (k - 2) ∧ orderOf (3 : ZMod (2 ^ k)) ≠ 2 ^ (k - 1) ∧
      ¬ IsCyclic (ZMod (2 ^ k))ˣ) ∧
    Nat.card (ZMod 2)ˣ = 1 ∧ IsCyclic (ZMod 2)ˣ ∧ IsCyclic (ZMod 4)ˣ ∧
    Nat.card (ZMod 4)ˣ = 2 ∧ orderOf (3 : ZMod 4) = 2 := by
  refine ⟨?_, by decide, ⟨by decide, ?_⟩, two_step, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p k hp hodd hk
    have : Fact p.Prime := ⟨hp⟩
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact absurd hodd (by decide)
    have hcyc : IsCyclic (ZMod (p ^ k))ˣ := ZMod.isCyclic_units_of_prime_pow p hp hp2 k
    have : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
    refine ⟨step_one p hp hodd, ?_, ?_, hcyc⟩
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have := ZMod.orderOf_one_add_prime hp hp2 m
      simpa using this
    · have hcard : Nat.card (ZMod (p ^ k))ˣ = p ^ (k - 1) * (p - 1) := by
        rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
          Nat.totient_prime_pow hp (by omega)]
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod (p ^ k))ˣ)
      have ho : orderOf g = p ^ (k - 1) * (p - 1) :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans hcard
      refine ⟨g ^ p ^ (k - 1), ?_⟩
      rw [orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero) (ho ▸ dvd_mul_right _ _), ho,
        Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  · rintro ⟨t, ⟨s, hs⟩, h⟩
    omega
  · intro k hk
    have ho := order_three k hk
    refine ⟨?_, ho, ?_, ?_⟩
    · rw [← ho]; exact pow_orderOf_eq_one _
    · rw [ho]
      intro h
      have := Nat.pow_right_injective le_rfl h
      omega
    · rw [ZMod.isCyclic_units_two_pow_iff]
      omega
  · rw [Nat.card_eq_fintype_card]; rfl
  · infer_instance
  · exact ZMod.isCyclic_units_four
  · rw [Nat.card_eq_fintype_card]; rfl
  · exact orderOf_eq_prime (p := 2) (by decide) (by decide)

/-- In a group where `g ^ N = 1`, having `p`-power order means being killed by `p ^ e`. -/
theorem primary_iff {G : Type*} [Monoid G] (p e N : ℕ) (hp : p.Prime) (g : G) (hN : g ^ N = 1)
    (h : ∀ m, p ^ m ∣ N → m ≤ e) : (∃ k, orderOf g = p ^ k) ↔ g ^ p ^ e = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have : k ≤ e := h k (hk ▸ orderOf_dvd_of_pow_eq_one hN)
    exact orderOf_dvd_iff_pow_eq_one.1 (hk ▸ pow_dvd_pow p this)
  · intro hg
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hg)
    exact ⟨k, hk⟩

theorem exp_le (p e N : ℕ) (hp : 2 ≤ p) (hN : 0 < N) (h : ∀ m < N, p ^ m ∣ N → m ≤ e) :
    ∀ m, p ^ m ∣ N → m ≤ e := by
  intro m hm
  refine h m ?_ hm
  have h1 := Nat.le_of_dvd hN hm
  have h2 : m < p ^ m := Nat.lt_pow_self hp
  omega

/-- x.grp.abelian.primary-decomposition.01.solution -/
theorem primary_01 :
    ∃ x y : Multiplicative (ZMod 12 × ZMod 18),
      Nat.card (Multiplicative (ZMod 12 × ZMod 18)) = 216 ∧
      orderOf x = 12 ∧ orderOf y = 18 ∧ IsComplement' (zpowers x) (zpowers y) ∧
      {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 2 ^ k} =
        ((zpowers (x ^ 3) ⊔ zpowers (y ^ 9) : Subgroup _) : Set _) ∧
      zpowers (x ^ 3) ⊓ zpowers (y ^ 9) = ⊥ ∧ orderOf (x ^ 3) = 4 ∧ orderOf (y ^ 9) = 2 ∧
      Nat.card {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 2 ^ k} = 8 ∧
      {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 3 ^ k} =
        ((zpowers (x ^ 4) ⊔ zpowers (y ^ 2) : Subgroup _) : Set _) ∧
      zpowers (x ^ 4) ⊓ zpowers (y ^ 2) = ⊥ ∧ orderOf (x ^ 4) = 3 ∧ orderOf (y ^ 2) = 9 ∧
      Nat.card {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 3 ^ k} = 27 ∧
      (∀ g : Multiplicative (ZMod 12 × ZMod 18), orderOf g ≠ 8) := by
  set x : Multiplicative (ZMod 12 × ZMod 18) := Multiplicative.ofAdd (1, 0) with hx
  set y : Multiplicative (ZMod 12 × ZMod 18) := Multiplicative.ofAdd (0, 1) with hy
  have ord : ∀ (g : Multiplicative (ZMod 12 × ZMod 18)) (n : ℕ), 0 < n → g ^ n = 1 →
      (∀ m < n, 0 < m → g ^ m ≠ 1) → orderOf g = n := fun g n h0 h1 h2 =>
    (orderOf_eq_iff h0).2 ⟨h1, h2⟩
  have o3 : orderOf (x ^ 3) = 4 := ord _ _ (by norm_num) (by decide) (by decide)
  have o9 : orderOf (y ^ 9) = 2 := ord _ _ (by norm_num) (by decide) (by decide)
  have o4 : orderOf (x ^ 4) = 3 := ord _ _ (by norm_num) (by decide) (by decide)
  have o2 : orderOf (y ^ 2) = 9 := ord _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
  have h216 : ∀ g : Multiplicative (ZMod 12 × ZMod 18), g ^ 216 = 1 := by
    intro g
    have : ∀ z : ZMod 12 × ZMod 18, (216 : ℕ) • z = 0 := by
      intro z
      have a : (216 : ZMod 12) = 0 := by decide
      have b : (216 : ZMod 18) = 0 := by decide
      ext <;> simp [a, b]
    exact congrArg Multiplicative.ofAdd (this g.toAdd)
  have i2 : ∀ g : Multiplicative (ZMod 12 × ZMod 18), (∃ k, orderOf g = 2 ^ k) ↔ g ^ 8 = 1 :=
    fun g => primary_iff 2 3 216 Nat.prime_two g (h216 g)
      (exp_le 2 3 216 le_rfl (by norm_num) (by decide +kernel))
  have i3 : ∀ g : Multiplicative (ZMod 12 × ZMod 18), (∃ k, orderOf g = 3 ^ k) ↔ g ^ 27 = 1 :=
    fun g => primary_iff 3 3 216 Nat.prime_three g (h216 g)
      (exp_le 3 3 216 (by norm_num) (by norm_num) (by decide +kernel))
  have memsup : ∀ (a b g : Multiplicative (ZMod 12 × ZMod 18)),
      g ∈ zpowers a ⊔ zpowers b ↔
        ∃ i ∈ Finset.range (orderOf a), ∃ j ∈ Finset.range (orderOf b), a ^ i * b ^ j = g := by
    intro a b g
    rw [mem_sup]
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hs ht
      obtain ⟨i, hi, rfl⟩ := hs
      obtain ⟨j, hj, rfl⟩ := ht
      exact ⟨i, hi, j, hj, rfl⟩
    · rintro ⟨i, _, j, _, rfl⟩
      exact ⟨_, npow_mem_zpowers a i, _, npow_mem_zpowers b j, rfl⟩
  have s2 : {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 2 ^ k} =
      ((zpowers (x ^ 3) ⊔ zpowers (y ^ 9) : Subgroup _) : Set _) := by
    ext g
    rw [Set.mem_ofPred_eq, i2, SetLike.mem_coe, memsup, o3, o9]
    revert g
    decide +kernel
  have s3 : {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 3 ^ k} =
      ((zpowers (x ^ 4) ⊔ zpowers (y ^ 2) : Subgroup _) : Set _) := by
    ext g
    rw [Set.mem_ofPred_eq, i3, SetLike.mem_coe, memsup, o4, o2]
    revert g
    decide +kernel
  have meet : ∀ a b : Multiplicative (ZMod 12 × ZMod 18),
      (∀ i ∈ Finset.range (orderOf a), ∀ j ∈ Finset.range (orderOf b),
        a ^ i = b ^ j → a ^ i = 1) → zpowers a ⊓ zpowers b = ⊥ := by
    intro a b h
    rw [eq_bot_iff]
    rintro g ⟨hs, ht⟩
    replace hs : g ∈ zpowers a := hs
    replace ht : g ∈ zpowers b := ht
    rw [mem_zpowers_iff_mem_range_orderOf, Finset.mem_image] at hs ht
    obtain ⟨i, hi, rfl⟩ := hs
    obtain ⟨j, hj, e⟩ := ht
    exact mem_bot.2 (h i hi j hj e.symm)
  have full : IsComplement' (zpowers x) (zpowers y) := by
    have ox : orderOf x = 12 := ord _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
    have oy : orderOf y = 18 := ord _ _ (by norm_num) (by decide +kernel) (by decide +kernel)
    apply isCompl'_of
    · intro g h1 h2
      have : zpowers x ⊓ zpowers y = ⊥ := by
        apply meet
        rw [ox, oy]
        decide +kernel
      have m : g ∈ zpowers x ⊓ zpowers y := ⟨h1, h2⟩
      rwa [this, mem_bot] at m
    · intro g
      have : ∃ i ∈ Finset.range 12, ∃ j ∈ Finset.range 18, x ^ i * y ^ j = g := by
        revert g
        decide +kernel
      obtain ⟨i, _, j, _, e⟩ := this
      exact ⟨_, npow_mem_zpowers x i, _, npow_mem_zpowers y j, e⟩
  refine ⟨x, y, ?_, ord _ _ (by norm_num) (by decide +kernel) (by decide +kernel),
    ord _ _ (by norm_num) (by decide +kernel) (by decide +kernel), full, s2, ?_, o3, o9, ?_, s3,
    ?_, o4, o2, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card,
      ZMod.card]
  · apply meet
    rw [o3, o9]
    decide +kernel
  · have : {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 2 ^ k} =
        {g | g ^ 8 = 1} := Set.ext i2
    rw [this, Nat.card_eq_fintype_card]
    decide +kernel
  · apply meet
    rw [o4, o2]
    decide +kernel
  · have : {g : Multiplicative (ZMod 12 × ZMod 18) | ∃ k, orderOf g = 3 ^ k} =
        {g | g ^ 27 = 1} := Set.ext i3
    rw [this, Nat.card_eq_fintype_card]
    decide +kernel
  · intro g h
    have h8 : g ^ 8 = 1 := h ▸ pow_orderOf_eq_one g
    have h4 : ∀ g : Multiplicative (ZMod 12 × ZMod 18), g ^ 8 = 1 → g ^ 4 = 1 := by
      decide +kernel
    have := orderOf_dvd_of_pow_eq_one (h4 g h8)
    rw [h] at this
    exact absurd this (by decide)

/-- x.grp.abelian.primary-decomposition.02.solution -/
theorem primary_02 :
    Nat.card (ZMod 35)ˣ = 24 ∧
    (fun a : (ZMod 35)ˣ => (a : ZMod 35)) '' {a | ∃ k, orderOf a = 2 ^ k} =
      {1, 6, 8, 13, 22, 27, 29, 34} ∧
    (fun a : (ZMod 35)ˣ => (a : ZMod 35)) '' {a | ∃ k, orderOf a = 3 ^ k} = {1, 11, 16} ∧
    ∃ a b : (ZMod 35)ˣ, (a : ZMod 35) = 22 ∧ (b : ZMod 35) = 16 ∧
      (∃ k, orderOf a = 2 ^ k) ∧ (∃ k, orderOf b = 3 ^ k) ∧ ((a * b : (ZMod 35)ˣ) : ZMod 35) = 2 ∧
      orderOf a = 4 ∧ orderOf b = 3 ∧ orderOf (a * b) = 12 := by
  have hc : Nat.card (ZMod 35)ˣ = 24 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have h24 : ∀ a : (ZMod 35)ˣ, a ^ 24 = 1 := fun a => hc ▸ pow_card_eq_one'
  have i2 : ∀ a : (ZMod 35)ˣ, (∃ k, orderOf a = 2 ^ k) ↔ a ^ 8 = 1 :=
    fun a => primary_iff 2 3 24 Nat.prime_two a (h24 a)
      (exp_le 2 3 24 le_rfl (by norm_num) (by decide))
  have i3 : ∀ a : (ZMod 35)ˣ, (∃ k, orderOf a = 3 ^ k) ↔ a ^ 3 = 1 := fun a => by
    have := primary_iff 3 1 24 Nat.prime_three a (h24 a)
      (exp_le 3 1 24 (by norm_num) (by norm_num) (by decide))
    rwa [pow_one] at this
  have img : ∀ (n : ℕ), 0 < n → ∀ (s : Finset (ZMod 35)),
      (∀ x : ZMod 35, x ^ n = 1 ↔ x ∈ s) →
      (fun a : (ZMod 35)ˣ => (a : ZMod 35)) '' {a | a ^ n = 1} = (s : Set (ZMod 35)) := by
    intro n hn s h
    ext x
    rw [Set.mem_image, Finset.mem_coe, ← h]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← Units.val_pow_eq_pow_val, ha, Units.val_one]
    · intro hx
      have hu : IsUnit x := IsUnit.of_pow_eq_one hx hn.ne'
      refine ⟨hu.unit, ?_, rfl⟩
      apply Units.ext
      simpa using hx
  have e2 : {a : (ZMod 35)ˣ | ∃ k, orderOf a = 2 ^ k} = {a | a ^ 8 = 1} := Set.ext i2
  have e3 : {a : (ZMod 35)ˣ | ∃ k, orderOf a = 3 ^ k} = {a | a ^ 3 = 1} := Set.ext i3
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [e2, img 8 (by norm_num) {1, 6, 8, 13, 22, 27, 29, 34} (by decide +kernel)]
    simp
  · rw [e3, img 3 (by norm_num) {1, 11, 16} (by decide +kernel)]
    simp
  · let a : (ZMod 35)ˣ := ⟨22, 8, by decide, by decide⟩
    let b : (ZMod 35)ˣ := ⟨16, 11, by decide, by decide⟩
    have oa : orderOf a = 4 :=
      orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)
    have ob : orderOf b = 3 := orderOf_eq_prime (p := 3) (by decide) (by decide)
    refine ⟨a, b, rfl, rfl, ⟨2, oa⟩, ⟨1, ob⟩, by decide, oa, ob, ?_⟩
    rw [(Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [oa, ob]; decide), oa, ob]

/-- x.grp.abelian.primary-decomposition.03.solution -/
theorem primary_03 :
    (∀ (A : Type*) [CommGroup A] [Finite A] (m : ℕ), Odd m → Nat.card A = 2 * m →
      ∃! t : A, orderOf t = 2) ∧
    (Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4 * 1 ∧
      Nat.card {g : Multiplicative (ZMod 2 × ZMod 2) | ∃ k, orderOf g = 2 ^ k} = 4 ∧
      (∀ g : Multiplicative (ZMod 2 × ZMod 2), g ≠ 1 → orderOf g = 2) ∧
      Nat.card {g : Multiplicative (ZMod 2 × ZMod 2) | orderOf g = 2} = 3 ∧
      ¬ ∃! t : Multiplicative (ZMod 2 × ZMod 2), orderOf t = 2) ∧
    (∀ (A : Type*) [CommGroup A] [Finite A], 9 ∣ Nat.card A →
      9 ≤ Nat.card {g : A | ∃ k, orderOf g = 3 ^ k}) ∧
    (Nat.card (Multiplicative (ZMod 3 × ZMod 3)) = 9 ∧
      (∀ g : Multiplicative (ZMod 3 × ZMod 3), g ^ 3 = 1) ∧
      ∀ g : Multiplicative (ZMod 3 × ZMod 3), orderOf g ≠ 9) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ m hm hA
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨P⟩ : Nonempty (Sylow 2 A) := inferInstance
    have hP : Nat.card P = 2 := by
      have hm0 : m ≠ 0 := by
        rintro rfl
        exact absurd hm (by decide)
      rw [P.card_eq_multiplicity, hA, Nat.factorization_mul two_ne_zero hm0,
        add_apply, Nat.prime_two.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hm.not_two_dvd_nat]
      rfl
    have inP : ∀ t : A, orderOf t = 2 → t ∈ P := by
      intro t ht
      have hz : IsPGroup 2 (zpowers t) :=
        IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one])
      obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
      have : (P : Subgroup A).Normal := inferInstance
      have : Subsingleton (Sylow 2 A) := (Sylow.unique_of_normal P this).instSubsingleton
      rw [Subsingleton.elim P Q]
      exact hQ (mem_zpowers t)
    have h2 : 2 ∣ Nat.card A := hA ▸ dvd_mul_right 2 m
    obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' 2 h2
    refine ⟨t, ht, fun s hs => ?_⟩
    have ne : ∀ u : A, orderOf u = 2 → u ≠ 1 := by
      rintro u hu rfl
      simp at hu
    obtain ⟨y, _, uniq⟩ := (Nat.card_eq_two_iff' (1 : P)).1 hP
    have a := uniq ⟨s, inP s hs⟩ (fun h => ne s hs (Subtype.ext_iff.1 h))
    have b := uniq ⟨t, inP t ht⟩ (fun h => ne t ht (Subtype.ext_iff.1 h))
    exact Subtype.ext_iff.1 (a.trans b.symm)
  · have o2 : ∀ g : Multiplicative (ZMod 2 × ZMod 2), orderOf g = 2 ↔ g ≠ 1 := by
      intro g
      constructor
      · rintro h rfl
        simp at h
      · intro h
        exact orderOf_eq_prime (p := 2)
          ((by decide : ∀ g : Multiplicative (ZMod 2 × ZMod 2), g ^ 2 = 1) g) h
    have all : {g : Multiplicative (ZMod 2 × ZMod 2) | ∃ k, orderOf g = 2 ^ k} = Set.univ := by
      apply Set.eq_univ_of_forall
      intro g
      by_cases h : g = 1
      · exact ⟨0, by rw [h, orderOf_one, pow_zero]⟩
      · exact ⟨1, by rw [(o2 g).2 h, pow_one]⟩
    refine ⟨?_, ?_, fun g h => (o2 g).2 h, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · rw [all, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]; rfl
    · have : {g : Multiplicative (ZMod 2 × ZMod 2) | orderOf g = 2} = {g | g ≠ 1} := Set.ext o2
      rw [this, Nat.card_eq_fintype_card]; rfl
    · rintro ⟨t, _, h⟩
      have a := h (Multiplicative.ofAdd (1, 0)) ((o2 _).2 (by decide))
      have b := h (Multiplicative.ofAdd (0, 1)) ((o2 _).2 (by decide))
      exact absurd (a.trans b.symm) (by decide)
  · intro A _ _ h9
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P⟩ : Nonempty (Sylow 3 A) := inferInstance
    have hP : 9 ≤ Nat.card P := by
      rw [P.card_eq_multiplicity]
      have : 2 ≤ (Nat.card A).factorization 3 :=
        (Nat.prime_three.pow_dvd_iff_le_factorization Nat.card_pos.ne').1 h9
      exact Nat.pow_le_pow_right (by norm_num : 0 < 3) this
    refine hP.trans (Nat.card_le_card_of_injective
      (fun g : P => (⟨(g : A), ?_⟩ : {g : A | ∃ k, orderOf g = 3 ^ k})) ?_)
    · obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.1 P.isPGroup g
      exact ⟨k, (orderOf_coe g).trans hk⟩
    · intro a b h
      exact Subtype.ext (Subtype.ext_iff.1 h :)
  · have h3 : ∀ g : Multiplicative (ZMod 3 × ZMod 3), g ^ 3 = 1 := by decide
    refine ⟨?_, h3, fun g h => ?_⟩
    · rw [Nat.card_eq_fintype_card]; rfl
    · have := orderOf_dvd_of_pow_eq_one (h3 g)
      rw [h] at this
      exact absurd this (by decide)

/-- x.grp.abelian.primary-decomposition.04.solution -/
theorem primary_04 (A : Type*) [CommGroup A] [Finite A] (m : ℕ) (p e : Fin m → ℕ)
    (hp : ∀ i, (p i).Prime) (hn : Nat.card A = ∏ i, p i ^ e i) (c : Fin m → ℤ)
    (hc : ∑ i, c i * ((Nat.card A / p i ^ e i : ℕ) : ℤ) = 1) (a : A) :
    a = ∏ i, a ^ (c i * ((Nat.card A / p i ^ e i : ℕ) : ℤ)) ∧
    ∀ i, (a ^ (c i * ((Nat.card A / p i ^ e i : ℕ) : ℤ))) ^ p i ^ e i = 1 ∧
      orderOf (a ^ (c i * ((Nat.card A / p i ^ e i : ℕ) : ℤ))) ∣ p i ^ e i ∧
      ∃ k, orderOf (a ^ (c i * ((Nat.card A / p i ^ e i : ℕ) : ℤ))) = p i ^ k := by
  have prodz : ∀ (s : Finset (Fin m)) (f : Fin m → ℤ), ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons j s hj ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add]
  refine ⟨by rw [prodz, hc, zpow_one], fun i => ?_⟩
  have hd : p i ^ e i ∣ Nat.card A :=
    hn ▸ Finset.dvd_prod_of_mem (fun i => p i ^ e i) (Finset.mem_univ i)
  have key : (a ^ (c i * ((Nat.card A / p i ^ e i : ℕ) : ℤ))) ^ p i ^ e i = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd,
      mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
  have o := orderOf_dvd_of_pow_eq_one key
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow (hp i)).1 o
  exact ⟨key, o, k, hk⟩

/-- x.grp.abelian.primary-decomposition.05.solution -/
theorem primary_05 :
    (∀ (A : Type*) [CommGroup A] [Finite A] (m : ℕ) (p e : Fin m → ℕ),
      (∀ i, (p i).Prime) → Function.Injective p → Nat.card A = ∏ i, p i ^ e i →
      ∀ a : Fin m → A, (∀ i, ∃ k, orderOf (a i) = p i ^ k) → ∏ i, a i = 1 →
        (∀ j, ∏ i, a i ^ (Nat.card A / p j ^ e j) = 1 ∧
          (∀ i, i ≠ j → a i ^ (Nat.card A / p j ^ e j) = 1) ∧
          a j ^ (Nat.card A / p j ^ e j) = 1 ∧
          orderOf (a j) ∣ Nat.card A / p j ^ e j ∧
          ¬ p j ∣ Nat.card A / p j ^ e j) ∧
        ∀ i, a i = 1) ∧
    (∃ a : Multiplicative (ZMod 2),
      a ^ Nat.card (Multiplicative (ZMod 2)) = 1 ∧ a ≠ 1) ∧
    (∃ H₁ H₂ H₃ : Subgroup (Multiplicative (ZMod 2 × ZMod 2)),
      H₁ ⊓ H₂ = ⊥ ∧ H₁ ⊓ H₃ = ⊥ ∧ H₂ ⊓ H₃ = ⊥ ∧
      ∃ x ∈ H₁, ∃ y ∈ H₂, ∃ z ∈ H₃, x * y * z = 1 ∧ x ≠ 1 ∧ y ≠ 1 ∧ z ≠ 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ m p e hp hinj hn a ha hprod
    have dvdn : ∀ i, p i ^ e i ∣ Nat.card A := fun i =>
      hn ▸ Finset.dvd_prod_of_mem (fun i => p i ^ e i) (Finset.mem_univ i)
    have qj : ∀ j, Nat.card A / p j ^ e j = ∏ i ∈ Finset.univ.erase j, p i ^ e i := by
      intro j
      rw [hn, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        Nat.mul_div_cancel_left _ (pow_pos (hp j).pos _)]
    have ndvd : ∀ j, ¬ p j ∣ Nat.card A / p j ^ e j := by
      intro j h
      rw [qj] at h
      obtain ⟨i, hi, hd⟩ := (hp j).prime.exists_mem_finset_dvd h
      have := (hp j).dvd_of_dvd_pow hd
      exact (Finset.mem_erase.1 hi).1 (hinj ((Nat.prime_dvd_prime_iff_eq (hp j) (hp i)).1 this).symm)
    have ord : ∀ i, orderOf (a i) ∣ p i ^ e i := by
      intro i
      obtain ⟨k, hk⟩ := ha i
      have h1 : p i ^ k ∣ Nat.card A := hk ▸ orderOf_dvd_natCard (a i)
      rw [← Nat.mul_div_cancel' (dvdn i)] at h1
      have h2 : Nat.Coprime (p i ^ k) (Nat.card A / p i ^ e i) :=
        Nat.Coprime.pow_left _ ((hp i).coprime_iff_not_dvd.2 (ndvd i))
      exact hk ▸ h2.dvd_of_dvd_mul_right h1
    have step : ∀ j, ∏ i, a i ^ (Nat.card A / p j ^ e j) = 1 ∧
          (∀ i, i ≠ j → a i ^ (Nat.card A / p j ^ e j) = 1) ∧
          a j ^ (Nat.card A / p j ^ e j) = 1 ∧
          orderOf (a j) ∣ Nat.card A / p j ^ e j ∧
          ¬ p j ∣ Nat.card A / p j ^ e j := by
      intro j
      have C : ∏ i, a i ^ (Nat.card A / p j ^ e j) = 1 := by
        rw [Finset.prod_pow, hprod, one_pow]
      have B : ∀ i, i ≠ j → a i ^ (Nat.card A / p j ^ e j) = 1 := by
        intro i hi
        apply orderOf_dvd_iff_pow_eq_one.1
        refine (ord i).trans ?_
        rw [qj]
        exact Finset.dvd_prod_of_mem (fun i => p i ^ e i)
          (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
      have D : a j ^ (Nat.card A / p j ^ e j) = 1 := by
        rwa [Finset.prod_eq_single j (fun i _ hi => B i hi)
          (fun h => absurd (Finset.mem_univ j) h)] at C
      exact ⟨C, B, D, orderOf_dvd_of_pow_eq_one D, ndvd j⟩
    refine ⟨step, fun j => ?_⟩
    have h2 : Nat.Coprime (orderOf (a j)) (Nat.card A / p j ^ e j) := by
      obtain ⟨k, hk⟩ := ha j
      rw [hk]
      exact Nat.Coprime.pow_left _ ((hp j).coprime_iff_not_dvd.2 (ndvd j))
    exact orderOf_eq_one_iff.1 (Nat.Coprime.eq_one_of_dvd h2 (step j).2.2.2.1)
  · exact ⟨Multiplicative.ofAdd 1, pow_card_eq_one', by decide⟩
  · have meet : ∀ u v : Multiplicative (ZMod 2 × ZMod 2), u ≠ 1 → v ≠ 1 → u ≠ v →
        zpowers u ⊓ zpowers v = ⊥ := by
      have two : ∀ w g : Multiplicative (ZMod 2 × ZMod 2), g ∈ zpowers w → g = 1 ∨ g = w := by
        intro w g hg
        obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hg
        have h2 : w ^ (2 : ℤ) = 1 :=
          (by decide : ∀ w : Multiplicative (ZMod 2 × ZMod 2), w ^ (2 : ℤ) = 1) w
        rcases Int.even_or_odd' k with ⟨r, rfl | rfl⟩
        · left; rw [zpow_mul, h2, one_zpow]
        · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      intro u v hu hv huv
      rw [eq_bot_iff]
      rintro g ⟨h1, h2⟩
      rcases two u g h1 with rfl | rfl
      · exact one_mem _
      · rcases two v g h2 with h | h
        · exact absurd h hu
        · exact absurd h huv
    refine ⟨zpowers (Multiplicative.ofAdd (1, 0)), zpowers (Multiplicative.ofAdd (0, 1)),
      zpowers (Multiplicative.ofAdd (1, 1)), meet _ _ (by decide) (by decide) (by decide),
      meet _ _ (by decide) (by decide) (by decide), meet _ _ (by decide) (by decide) (by decide),
      _, mem_zpowers _, _, mem_zpowers _, _, mem_zpowers _, by decide, by decide, by decide,
      by decide⟩

/-- x.grp.abelian.primary-decomposition.06.solution -/
theorem primary_06 :
    (∀ m n : ℕ, Nat.Coprime m n → ∃ u v : ℤ, u * m + v * n = 1) ∧
    (∀ (G : Type*) [Group G] (m n : ℕ) (u v : ℤ), Nat.Coprime m n → u * m + v * n = 1 →
      (∀ g : G, g ^ (m * n) = 1) → ∀ g : G,
        g = g ^ (u * m) * g ^ (v * n) ∧ (g ^ (v * n)) ^ m = 1 ∧ (g ^ (u * m)) ^ n = 1 ∧
        (g ^ m = 1 → g ^ n = 1 → g = 1)) ∧
    ((∀ g : Equiv.Perm (Fin 3), g ^ (2 * 3) = 1) ∧
     (∀ g : Equiv.Perm (Fin 3), orderOf g = 1 ∨ orderOf g = 2 ∨ orderOf g = 3) ∧
     (∀ g : Equiv.Perm (Fin 3), g = g ^ (-2 : ℤ) * g ^ (3 : ℤ) ∧
        (g ^ (-2 : ℤ)) ^ 3 = 1 ∧ (g ^ (3 : ℤ)) ^ 2 = 1) ∧
     {g : Equiv.Perm (Fin 3) | g ^ 2 = 1} =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} ∧
     (¬ ∃ H : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = {g | g ^ 2 = 1}) ∧
     Nat.card {g : Equiv.Perm (Fin 3) | g ^ 2 = 1} = 4 ∧
     Nat.card {g : Equiv.Perm (Fin 3) | g ^ 3 = 1} = 3 ∧
     (∀ g : Equiv.Perm (Fin 3),
        Nat.card {q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) |
          q.1 ^ 2 = 1 ∧ q.2 ^ 3 = 1 ∧ q.1 * q.2 = g} = if orderOf g = 2 then 3 else 1) ∧
     (∀ (H K : Type) [Group H] [Group K], Nat.card H = 2 → Nat.card K = 3 →
        IsEmpty (Equiv.Perm (Fin 3) ≃* H × K))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n h
    refine ⟨Nat.gcdA m n, Nat.gcdB m n, ?_⟩
    have := Nat.gcd_eq_gcd_ab m n
    rw [h.gcd_eq_one] at this
    push_cast at this
    rw [this]; ring
  · intro G _ m n u v hc huv hg g
    refine ⟨by rw [← zpow_add, huv, zpow_one], ?_, ?_, fun h1 h2 => ?_⟩
    · rw [← zpow_natCast, ← zpow_mul, mul_assoc, mul_comm (n : ℤ), ← Nat.cast_mul, mul_comm v,
        zpow_mul, zpow_natCast, hg, one_zpow]
    · rw [← zpow_natCast, ← zpow_mul, mul_assoc, ← Nat.cast_mul, mul_comm u, zpow_mul,
        zpow_natCast, hg, one_zpow]
    · have a := orderOf_dvd_of_pow_eq_one h1
      have b := orderOf_dvd_of_pow_eq_one h2
      have := Nat.dvd_gcd a b
      rw [hc.gcd_eq_one, Nat.dvd_one] at this
      exact orderOf_eq_one_iff.1 this
  · have h6 : ∀ g : Equiv.Perm (Fin 3), g ^ (2 * 3) = 1 := by decide
    have ords : ∀ g : Equiv.Perm (Fin 3), (g = 1 ∧ orderOf g = 1) ∨ orderOf g = 2 ∧ g ^ 2 = 1 ∨
        orderOf g = 3 ∧ g ^ 2 ≠ 1 := by
      intro g
      have key : ∀ g : Equiv.Perm (Fin 3), g = 1 ∨ (g ^ 2 = 1 ∧ g ≠ 1) ∨ (g ^ 3 = 1 ∧ g ^ 2 ≠ 1) := by
        decide
      rcases key g with rfl | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl ⟨rfl, orderOf_one⟩
      · exact Or.inr (Or.inl ⟨orderOf_eq_prime (p := 2) h h', h⟩)
      · refine Or.inr (Or.inr ⟨orderOf_eq_prime (p := 3) h ?_, h'⟩)
        rintro rfl
        exact h' (one_pow 2)
    have set2 : {g : Equiv.Perm (Fin 3) | g ^ 2 = 1} =
        {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      revert g
      decide
    refine ⟨h6, ?_, ?_, set2, ?_, ?_, ?_, ?_, ?_⟩
    · intro g
      rcases ords g with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · decide
    · rintro ⟨H, hH⟩
      have mem : ∀ g : Equiv.Perm (Fin 3), g ^ 2 = 1 → g ∈ H := fun g hg => by
        rw [← SetLike.mem_coe, hH]; exact hg
      have h := H.mul_mem (mem (Equiv.swap 0 1) (by decide)) (mem (Equiv.swap 1 2) (by decide))
      rw [← SetLike.mem_coe, hH] at h
      exact absurd h (show ¬ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) ^ 2 = 1 by decide)
    · rw [Nat.card_eq_fintype_card]; rfl
    · rw [Nat.card_eq_fintype_card]; rfl
    · intro g
      have cnt : ∀ g : Equiv.Perm (Fin 3),
          Fintype.card {q : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) |
            q.1 ^ 2 = 1 ∧ q.2 ^ 3 = 1 ∧ q.1 * q.2 = g} =
            if g ^ 2 = 1 ∧ g ≠ 1 then 3 else 1 := by decide +kernel
      rw [Nat.card_eq_fintype_card, cnt]
      rcases ords g with ⟨h1, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · simp [h1]
      · have : g ≠ 1 := by
          rintro rfl
          simp at h
        simp [h, h', this]
      · simp [h, h']
    · intro H K _ _ hH hK
      refine ⟨fun f => ?_⟩
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
      have : IsCyclic H := isCyclic_of_prime_card hH
      have : IsCyclic K := isCyclic_of_prime_card hK
      have cH : ∀ a b : H, a * b = b * a := fun a b => by
        let := IsCyclic.commGroup (α := H)
        exact mul_comm a b
      have cK : ∀ a b : K, a * b = b * a := fun a b => by
        let := IsCyclic.commGroup (α := K)
        exact mul_comm a b
      have comm : ∀ a b : Equiv.Perm (Fin 3), a * b = b * a := fun a b => by
        apply f.injective
        rw [map_mul, map_mul]
        exact Prod.ext (cH _ _) (cK _ _)
      exact absurd (comm (Equiv.swap 0 1) (Equiv.swap 1 2)) (by decide)

end Arche.Lessons.Sol.L4.B2
