import Mathlib

/-!
Certificates for eight witnesses of false claims in the zoo cluster.
-/

namespace Arche.Lessons.Sol.L8.B2

open Equiv
open scoped commutatorElement

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-! ### The unitriangular group `H_p` -/

section Heisenberg

variable {p : ℕ}

/-- The matrix `U(a, b, c)`. -/
def U (a b c : ZMod p) : Matrix (Fin 3) (Fin 3) (ZMod p) := !![1, a, c; 0, 1, b; 0, 0, 1]

lemma U_mul (a b c a' b' c' : ZMod p) :
    U a b c * U a' b' c' = U (a + a') (b + b') (c + c' + a * b') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma U_one : U (0 : ZMod p) 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U]

/-- `U(a, b, c)` as an invertible matrix. -/
def u (a b c : ZMod p) : GL (Fin 3) (ZMod p) :=
  ⟨U a b c, U (-a) (-b) (-c + a * b),
    by rw [U_mul, ← U_one]; congr 1 <;> ring,
    by rw [U_mul, ← U_one]; congr 1 <;> ring⟩

lemma u_mul (a b c a' b' c' : ZMod p) :
    u a b c * u a' b' c' = u (a + a') (b + b') (c + c' + a * b') :=
  Units.ext (U_mul ..)

lemma u_one : u (0 : ZMod p) 0 0 = 1 := Units.ext U_one

lemma u_inv (a b c : ZMod p) : (u a b c)⁻¹ = u (-a) (-b) (-c + a * b) := Units.ext rfl

lemma u_inj {a b c a' b' c' : ZMod p} : u a b c = u a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have h' : U a b c = U a' b' c' := congrArg Units.val h
    have h1 := congrFun (congrFun h' 0) 1
    have h2 := congrFun (congrFun h' 1) 2
    have h3 := congrFun (congrFun h' 0) 2
    simp [U] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- The group of upper unitriangular `3 × 3` matrices over `ZMod p`. -/
def H (p : ℕ) : Subgroup (GL (Fin 3) (ZMod p)) where
  carrier := {g | ∃ a b c, g = u a b c}
  one_mem' := ⟨0, 0, 0, u_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
    exact ⟨_, _, _, u_mul ..⟩
  inv_mem' := by
    rintro _ ⟨a, b, c, rfl⟩
    exact ⟨_, _, _, u_inv ..⟩

/-- `U(a, b, c)` as an element of `H p`. -/
def h (a b c : ZMod p) : H p := ⟨u a b c, a, b, c, rfl⟩

lemma h_surj (g : H p) : ∃ a b c, g = h a b c := by
  obtain ⟨g, a, b, c, rfl⟩ := g
  exact ⟨a, b, c, rfl⟩

lemma h_inj {a b c a' b' c' : ZMod p} : h a b c = h a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  exact Subtype.ext_iff.trans u_inj

lemma h_mul (a b c a' b' c' : ZMod p) :
    h a b c * h a' b' c' = h (a + a') (b + b') (c + c' + a * b') :=
  Subtype.ext (u_mul ..)

lemma h_one : h (0 : ZMod p) 0 0 = 1 := Subtype.ext u_one

lemma h_inv (a b c : ZMod p) : (h a b c)⁻¹ = h (-a) (-b) (-c + a * b) := Subtype.ext (u_inv ..)

lemma h_pow (a b c : ZMod p) (n : ℕ) :
    h a b c ^ n = h ((n : ZMod p) * a) ((n : ZMod p) * b)
      ((n : ZMod p) * c + ((n.choose 2 : ℕ) : ZMod p) * (a * b)) := by
  induction n with
  | zero => simp [h_one]
  | succ n ih =>
    rw [pow_succ, ih, h_mul, h_inj]
    refine ⟨by push_cast; ring, by push_cast; ring, ?_⟩
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    push_cast; ring

lemma H_card [Fact p.Prime] : Nat.card (H p) = p ^ 3 := by
  have e : Function.Bijective (fun t : ZMod p × ZMod p × ZMod p => h t.1 t.2.1 t.2.2) := by
    constructor
    · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ e
      obtain ⟨rfl, rfl, rfl⟩ := h_inj.1 e
      rfl
    · intro g
      obtain ⟨a, b, c, rfl⟩ := h_surj g
      exact ⟨(a, b, c), rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ e), Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  ring

lemma H_order [Fact p.Prime] (hp : p ≠ 2) (g : H p) (hg : g ≠ 1) : orderOf g = p := by
  have hP : p.Prime := Fact.out
  have h2 : 2 < p := lt_of_le_of_ne hP.two_le (Ne.symm hp)
  refine orderOf_eq_prime ?_ hg
  obtain ⟨a, b, c, rfl⟩ := h_surj g
  have hc : ((p.choose 2 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 (hP.dvd_choose_self (by decide) h2)
  rw [h_pow, ← h_one, h_inj, hc, ZMod.natCast_self]
  simp

lemma H_noncomm [Fact p.Prime] :
    h (1 : ZMod p) 0 0 * h 0 1 0 = h 1 1 1 ∧ h (0 : ZMod p) 1 0 * h 1 0 0 = h 1 1 0 ∧
    h (1 : ZMod p) 0 0 * h 0 1 0 ≠ h 0 1 0 * h 1 0 0 := by
  have h1 : h (1 : ZMod p) 0 0 * h 0 1 0 = h 1 1 1 := by rw [h_mul, h_inj]; simp
  have h2 : h (0 : ZMod p) 1 0 * h 1 0 0 = h 1 1 0 := by rw [h_mul, h_inj]; simp
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, Ne, h_inj]
  simp

end Heisenberg

/-- grp.zoo.false-exponent-p-implies-abelian.witness -/
theorem exponent_p_implies_abelian_witness :
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      Nat.card (H p) = p ^ 3 ∧ (∀ g : H p, g ≠ 1 → orderOf g = p) ∧
      h (1 : ZMod p) 0 0 * h 0 1 0 = h 1 1 1 ∧ h (0 : ZMod p) 1 0 * h 1 0 0 = h 1 1 0 ∧
      h (1 : ZMod p) 0 0 * h 0 1 0 ≠ h 0 1 0 * h 1 0 0) ∧
    (h (1 : ZMod 2) 1 0 ^ 2 = h 0 0 1 ∧ h (0 : ZMod 2) 0 1 ≠ 1) ∧
    (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G],
      (∀ g : G, g ≠ 1 → orderOf g = p) → (∃ a b : G, a * b ≠ b * a) → 27 ≤ Nat.card G) ∧
    Nat.card (H 3) = 27 ∧
    ¬ (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G],
      (∀ g : G, g ≠ 1 → orderOf g = p) → ∀ a b : G, a * b = b * a) := by
  have c27 : Nat.card (H 3) = 27 := by rw [H_card]; norm_num
  refine ⟨fun p _ hp => ⟨H_card, H_order hp, H_noncomm⟩, ⟨?_, ?_⟩, ?_, c27, ?_⟩
  · rw [h_pow, h_inj]; decide
  · rw [← h_one, Ne, h_inj]; decide
  · intro p hp G _ _ hord ⟨a, b, hab⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := by
      intro g
      refine ⟨1, ?_⟩
      rw [pow_one]
      by_cases hg : g = 1
      · rw [hg, one_pow]
      · rw [← hord g hg, pow_orderOf_eq_one]
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 hpg
    have hp2 : p ≠ 2 := by
      rintro rfl
      apply hab
      have sq : ∀ x : G, x * x = 1 := by
        intro x
        by_cases hx : x = 1
        · simp [hx]
        · rw [← pow_two, ← hord x hx, pow_orderOf_eq_one]
      have inv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (sq x)
      calc a * b = (a * b)⁻¹ := (inv _).symm
        _ = b * a := by rw [mul_inv_rev, inv, inv]
    have hk3 : 3 ≤ k := by
      by_contra hk3
      apply hab
      interval_cases k
      · have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 (by simpa using hk)).1
        exact Subsingleton.elim _ _
      · have : IsCyclic G := isCyclic_of_prime_card (p := p) (by simpa using hk)
        let _ := IsCyclic.commGroup (α := G)
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
        obtain ⟨m, rfl⟩ := hg a
        obtain ⟨n, rfl⟩ := hg b
        exact zpow_mul_comm g m n
      · have := IsPGroup.isMulCommutative_of_card_eq_prime_sq hk
        exact mul_comm' a b
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ p ^ 3 := Nat.pow_le_pow_left hp3 3
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk3
      _ = Nat.card G := hk.symm
  · intro hall
    exact (H_noncomm (p := 3)).2.2
      (hall 3 Nat.prime_three (H 3) (H_order (by decide)) _ _)

lemma central_commutator_power {G : Type*} [Group G] (hc : ∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G)
    (x y : G) (n : ℕ) : (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2 := by
  set c := ⁅y, x⁆ with hcdef
  have hz : ∀ g : G, Commute c g := fun g => (Subgroup.mem_center_iff.1 (hc y x) g).symm
  have yx : y * x = c * (x * y) := by rw [hcdef, commutatorElement_def]; group
  have ynx : ∀ n : ℕ, y ^ n * x = c ^ n * (x * y ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc y ^ (n + 1) * x = y ^ n * (y * x) := by rw [pow_succ, mul_assoc]
        _ = y ^ n * c * (x * y) := by rw [yx]; group
        _ = c * (y ^ n * x) * y := by rw [← (hz (y ^ n)).eq]; group
        _ = c * (c ^ n * (x * y ^ n)) * y := by rw [ih]
        _ = c ^ (n + 1) * (x * y ^ (n + 1)) := by
          rw [pow_succ' c n, pow_succ y n]; group
  induction n with
  | zero => simp
  | succ n ih =>
    have e : (n + 1).choose 2 = n + n.choose 2 := by
      rw [Nat.choose_succ_succ', Nat.choose_one_right]
    calc (x * y) ^ (n + 1) = x ^ n * y ^ n * c ^ n.choose 2 * (x * y) := by rw [pow_succ, ih]
      _ = x ^ n * (y ^ n * x) * y * c ^ n.choose 2 := by
        rw [mul_assoc (x ^ n * y ^ n), ((hz (x * y)).pow_left _).eq]; group
      _ = x ^ n * c ^ n * (x * y ^ n) * y * c ^ n.choose 2 := by rw [ynx]; group
      _ = x ^ n * x * y ^ n * y * (c ^ n * c ^ n.choose 2) := by
        have k := ((hz (x * y ^ n * y)).pow_left n).eq
        calc x ^ n * c ^ n * (x * y ^ n) * y * c ^ n.choose 2
            = x ^ n * (c ^ n * (x * y ^ n * y)) * c ^ n.choose 2 := by group
          _ = x ^ n * (x * y ^ n * y * c ^ n) * c ^ n.choose 2 := by rw [k]
          _ = _ := by group
      _ = x ^ (n + 1) * y ^ (n + 1) * c ^ (n + 1).choose 2 := by
        rw [e, pow_add c, pow_succ x, pow_succ y]; group

/-- grp.zoo.false-exponent-p-means-abelian.witness -/
theorem exponent_p_means_abelian_witness :
    (Nat.card {g : H 3 // g ≠ 1} = 26 ∧ (∀ g : H 3, g ≠ 1 → orderOf g = 3)) ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      (∀ g : H p, g ≠ 1 → orderOf g = p) ∧
      h (1 : ZMod p) 0 0 * h 0 1 0 = h 1 1 1 ∧ h (0 : ZMod p) 1 0 * h 1 0 0 = h 1 1 0 ∧
      h (1 : ZMod p) 0 0 * h 0 1 0 ≠ h 0 1 0 * h 1 0 0) ∧
    (∀ (G : Type*) [Group G], (∀ a b : G, ⁅a, b⁆ ∈ Subgroup.center G) →
      (∀ (x y : G) (n : ℕ), (x * y) ^ n = x ^ n * y ^ n * ⁅y, x⁆ ^ n.choose 2) ∧
      ((∀ g : G, g ^ 2 = 1) → ∀ x y : G, ⁅y, x⁆ = 1) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → (∀ g : G, g ^ p = 1) →
        p ∣ p.choose 2 ∧ ∀ x y : G, ⁅y, x⁆ ^ p.choose 2 = 1)) ∧
    ¬ (∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G],
      (∀ g : G, g ≠ 1 → orderOf g = p) → ∀ a b : G, a * b = b * a) := by
  refine ⟨⟨?_, H_order (by decide)⟩, fun p _ hp => ⟨H_order hp, H_noncomm⟩, ?_, ?_⟩
  · have : Finite (H 3) := Nat.finite_of_card_ne_zero (by rw [H_card]; norm_num)
    have := Fintype.ofFinite (H 3)
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, H_card]
    norm_num
  · intro G _ hc
    refine ⟨central_commutator_power hc, ?_, ?_⟩
    · intro h2 x y
      have := central_commutator_power hc x y 2
      rw [h2, h2, h2] at this
      simpa using this.symm
    · intro p hP hp hpow
      have h2 : 2 < p := lt_of_le_of_ne hP.two_le (Ne.symm hp)
      have d : p ∣ p.choose 2 := hP.dvd_choose_self (by decide) h2
      refine ⟨d, fun x y => ?_⟩
      obtain ⟨m, hm⟩ := d
      rw [hm, pow_mul, hpow, one_pow]
  · intro hall
    exact (H_noncomm (p := 3)).2.2
      (hall 3 Nat.prime_three (H 3) (H_order (by decide)) _ _)

/-! ### Faithful actions and the centre -/

lemma inl_mem_center {N K : Type*} [CommGroup N] [Group K] (φ : K →* MulAut N) (n : N) :
    (SemidirectProduct.inl n : N ⋊[φ] K) ∈ Subgroup.center (N ⋊[φ] K) ↔ ∀ k, φ k n = n := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hz k
    have := congrArg SemidirectProduct.left (hz (SemidirectProduct.inr k))
    simpa using this
  · intro hz g
    ext
    · simp [hz, mul_comm]
    · simp

abbrev C4 := Multiplicative (ZMod 4)
abbrev C2 := Multiplicative (ZMod 2)

/-- The action of `C2` on `C4` by inversion. -/
def inv4 : C2 →* MulAut C4 where
  toFun k := if k = 1 then 1 else MulEquiv.inv C4
  map_one' := ite_eq_left rfl
  map_mul' a b := by
    refine MulEquiv.ext fun x => ?_
    revert a b x
    decide

def toD4 : DihedralGroup 4 → C4 ⋊[inv4] C2
  | .r i => ⟨Multiplicative.ofAdd i, 1⟩
  | .sr i => SemidirectProduct.inr (Multiplicative.ofAdd 1) *
      SemidirectProduct.inl (Multiplicative.ofAdd i)

lemma D4_iso : Nonempty (DihedralGroup 4 ≃* C4 ⋊[inv4] C2) := by
  have m : ∀ a b : DihedralGroup 4, (toD4 (a * b)).left = (toD4 a * toD4 b).left ∧
      (toD4 (a * b)).right = (toD4 a * toD4 b).right := by decide
  have i : ∀ a b : DihedralGroup 4, (toD4 a).left = (toD4 b).left →
      (toD4 a).right = (toD4 b).right → a = b := by decide
  have s : ∀ (n : C4) (k : C2), ∃ a : DihedralGroup 4, (toD4 a).left = n ∧ (toD4 a).right = k := by
    decide
  refine ⟨MulEquiv.ofBijective (MulHom.mk toD4 fun a b => ?_) ⟨fun a b e => ?_, fun g => ?_⟩⟩
  · exact SemidirectProduct.ext (m a b).1 (m a b).2
  · exact i a b (congrArg SemidirectProduct.left e) (congrArg SemidirectProduct.right e)
  · obtain ⟨a, h1, h2⟩ := s g.left g.right
    exact ⟨a, SemidirectProduct.ext h1 h2⟩

section Shear

variable (p : ℕ)

/-- The matrices `U(0, b, c)`. -/
def NN : Subgroup (H p) where
  carrier := {g | ∃ b c, g = h 0 b c}
  one_mem' := ⟨0, 0, h_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨b, c, rfl⟩ ⟨b', c', rfl⟩
    exact ⟨b + b', c + c', by rw [h_mul, h_inj]; simp⟩
  inv_mem' := by
    rintro _ ⟨b, c, rfl⟩
    exact ⟨-b, -c, by rw [h_inv, h_inj]; simp⟩

def KK : Subgroup (H p) := Subgroup.zpowers (h 1 0 0)

variable {p}

lemma shear (a b c : ZMod p) : h a 0 0 * h 0 b c * (h a 0 0)⁻¹ = h 0 b (c + a * b) := by
  rw [h_inv, h_mul, h_mul, h_inj]
  refine ⟨by ring, by ring, by ring⟩

lemma h_a_pow (n : ℕ) : h (1 : ZMod p) 0 0 ^ n = h (n : ZMod p) 0 0 := by
  rw [h_pow, h_inj]; simp

lemma mem_KK [NeZero p] (g : H p) : g ∈ KK p ↔ ∃ a, g = h a 0 0 := by
  constructor
  · intro hg
    have : Finite (H p) := inferInstance
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 (mem_powers_iff_mem_zpowers.2 hg)
    exact ⟨(n : ZMod p), h_a_pow n⟩
  · rintro ⟨a, rfl⟩
    have : h a 0 0 = h (1 : ZMod p) 0 0 ^ a.val := by
      rw [h_a_pow, ZMod.natCast_zmod_val]
    rw [this]
    exact Subgroup.npow_mem_zpowers _ _

instance NN_normal : (NN p).Normal where
  conj_mem := by
    rintro _ ⟨b, c, rfl⟩ g
    obtain ⟨x, y, z, rfl⟩ := h_surj g
    exact ⟨b, c + x * b, by
      rw [h_inv, h_mul, h_mul, h_inj]; exact ⟨by ring, by ring, by ring⟩⟩

lemma NN_compl [NeZero p] : (NN p).IsComplement' (KK p) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    rintro x ⟨b, c, rfl⟩ hx
    obtain ⟨a, ha⟩ := (mem_KK _).1 hx
    obtain ⟨-, rfl, rfl⟩ := h_inj.1 ha
    exact h_one
  · refine Set.eq_univ_of_forall fun g => ?_
    obtain ⟨a, b, c, rfl⟩ := h_surj g
    refine ⟨h 0 b c, ⟨b, c, rfl⟩, h a 0 0, (mem_KK _).2 ⟨a, rfl⟩, ?_⟩
    change h 0 b c * h a 0 0 = h a b c
    rw [h_mul, h_inj]; simp

lemma H_center (g : H p) : g ∈ Subgroup.center (H p) ↔ ∃ c, g = h 0 0 c := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro hz
    obtain ⟨a, b, c, rfl⟩ := h_surj g
    have h1 := hz (h 1 0 0)
    have h2 := hz (h 0 1 0)
    rw [h_mul, h_mul, h_inj] at h1 h2
    have hb : b = 0 := by linear_combination h1.2.2
    have ha : a = 0 := by linear_combination -h2.2.2
    exact ⟨c, by rw [ha, hb]⟩
  · rintro ⟨c, rfl⟩ x
    obtain ⟨a', b', c', rfl⟩ := h_surj x
    rw [h_mul, h_mul, h_inj]
    exact ⟨by ring, by ring, by ring⟩

lemma H_center_card [NeZero p] : Nat.card (Subgroup.center (H p)) = p := by
  have e : Function.Bijective (fun c : ZMod p =>
      (⟨h 0 0 c, (H_center _).2 ⟨c, rfl⟩⟩ : Subgroup.center (H p))) := by
    constructor
    · intro c c' e
      exact (h_inj.1 (congrArg Subtype.val e)).2.2
    · rintro ⟨g, hg⟩
      obtain ⟨c, rfl⟩ := (H_center g).1 hg
      exact ⟨c, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ e), Nat.card_zmod]

end Shear

/-- grp.zoo.false-faithful-action-gives-trivial-centre.witness -/
theorem faithful_action_centre_witness :
    (Function.Injective inv4 ∧ (∃ n : C4, inv4 (Multiplicative.ofAdd 1) n ≠ n) ∧
      (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 4)) : C4 ⋊[inv4] C2) ≠ 1 ∧
      (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 4)) : C4 ⋊[inv4] C2) ∈
        Subgroup.center (C4 ⋊[inv4] C2) ∧
      (Multiplicative.ofAdd (2 : ZMod 4)) = (Multiplicative.ofAdd (2 : ZMod 4))⁻¹ ∧
      Nonempty (DihedralGroup 4 ≃* C4 ⋊[inv4] C2)) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      (NN p).Normal ∧ (∀ x y : NN p, x * y = y * x) ∧ (NN p).IsComplement' (KK p) ∧
      (∀ b c : ZMod p, h 1 0 0 * h 0 b c * (h 1 0 0)⁻¹ = h 0 b (c + b)) ∧
      (∀ k ∈ KK p, (∀ n ∈ NN p, k * n * k⁻¹ = n) → k = 1) ∧
      (∀ c : ZMod p, ∀ k ∈ KK p, k * h 0 0 c * k⁻¹ = h 0 0 c) ∧
      (∀ g : H p, g ∈ Subgroup.center (H p) ↔ ∃ c, g = h 0 0 c) ∧
      Nat.card (Subgroup.center (H p)) = p ∧ Subgroup.center (H p) ≠ ⊥) ∧
    (∀ (N K : Type) [CommGroup N] [Group K] (φ : K →* MulAut N) (n : N),
      (SemidirectProduct.inl n : N ⋊[φ] K) ∈ Subgroup.center (N ⋊[φ] K) ↔ ∀ k, φ k n = n) ∧
    ¬ (∀ (N K : Type) [CommGroup N] [Group K] (φ : K →* MulAut N), Function.Injective φ →
      Subgroup.center (N ⋊[φ] K) = ⊥) := by
  have inj : Function.Injective inv4 := by
    refine (injective_iff_map_eq_one inv4).2 fun k hk => ?_
    have := DFunLike.congr_fun hk (Multiplicative.ofAdd (1 : ZMod 4))
    revert this; clear hk; revert k; decide
  have ne : (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 4)) : C4 ⋊[inv4] C2) ≠ 1 := by
    intro e
    have := congrArg SemidirectProduct.left e
    revert this
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left]
    decide
  have mem : (SemidirectProduct.inl (Multiplicative.ofAdd (2 : ZMod 4)) : C4 ⋊[inv4] C2) ∈
      Subgroup.center (C4 ⋊[inv4] C2) := by
    rw [inl_mem_center]
    decide
  refine ⟨⟨inj, by decide, ne, mem, by decide, D4_iso⟩, ?_,
    fun N K _ _ φ n => inl_mem_center φ n, ?_⟩
  · intro p _
    have hP : p.Prime := Fact.out
    have hz : Subgroup.center (H p) ≠ ⊥ := by
      intro e
      have := H_center_card (p := p)
      rw [e, Subgroup.card_bot] at this
      exact hP.one_lt.ne this
    refine ⟨NN_normal, ?_, NN_compl, ?_, ?_, ?_, H_center, H_center_card, hz⟩
    · rintro ⟨_, b, c, rfl⟩ ⟨_, b', c', rfl⟩
      refine Subtype.ext ?_
      change h 0 b c * h 0 b' c' = h 0 b' c' * h 0 b c
      rw [h_mul, h_mul, h_inj]
      exact ⟨by ring, by ring, by ring⟩
    · intro b c
      rw [shear, one_mul]
    · intro k hk hfix
      obtain ⟨a, rfl⟩ := (mem_KK _).1 hk
      have := hfix (h 0 1 0) ⟨1, 0, rfl⟩
      rw [shear, h_inj] at this
      have ha : a = 0 := by simpa using this.2.2
      rw [ha, h_one]
    · intro c k hk
      obtain ⟨a, rfl⟩ := (mem_KK _).1 hk
      rw [shear, mul_zero, add_zero]
  · intro hall
    have := hall C4 C2 inv4 inj
    rw [this, Subgroup.mem_bot] at mem
    exact ne mem

/-! ### Five-cycles in `A5` -/

def x5 : Perm (Fin 5) := List.formPerm [0, 1, 2, 3, 4]

/-- `(2 3 5 4)` in the atom's numbering. -/
def s5 : Perm (Fin 5) := List.formPerm [1, 2, 4, 3]

lemma five_iff (g : Perm (Fin 5)) :
    (g.IsCycle ∧ g.supportFinset.card = 5) ↔ (g ^ 5 = 1 ∧ g ≠ 1) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  constructor
  · rintro ⟨c, s⟩
    have o : orderOf g = 5 := by rw [c.orderOf, s]
    have h5 := pow_orderOf_eq_one g
    rw [o] at h5
    refine ⟨h5, ?_⟩
    rintro rfl
    rw [orderOf_one] at o
    omega
  · rintro ⟨h1, h2⟩
    have o : orderOf g = 5 := orderOf_eq_prime h1 h2
    have le : g.supportFinset.card ≤ 5 :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
    have c : g.IsCycle := Perm.isCycle_of_prime_order (by rw [o]; exact Nat.prime_five) (by omega)
    exact ⟨c, by rw [← c.orderOf, o]⟩

set_option maxRecDepth 20000 in
lemma conj_odd : ∀ t : Perm (Fin 5), t * x5 * t⁻¹ = x5 ^ 2 → Perm.sign t = -1 := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma class_twelve : ∀ g : Perm (Fin 5), g ^ 5 = 1 → g ≠ 1 →
    ((Finset.univ.filter fun k : Perm (Fin 5) => Perm.sign k = 1).image
      fun k => k * g * k⁻¹).card = 12 := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma cent_five : ∀ g : Perm (Fin 5), g ^ 5 = 1 → g ≠ 1 → ∀ k : Perm (Fin 5),
    k * g = g * k → (∃ n : Fin 5, k = g ^ (n : ℕ)) ∧ Perm.sign k = 1 := by
  decide +kernel

set_option maxRecDepth 20000 in
lemma cent_other : ∀ g : Perm (Fin 5), (g ^ 2 = 1 ∨ g ^ 3 = 1) → g ≠ 1 → Perm.sign g = 1 →
    ∃ k : Perm (Fin 5), Perm.sign k = -1 ∧ k * g = g * k := by
  decide +kernel

/-- grp.zoo.false-five-cycles-form-one-class-in-a5.witness -/
theorem five_cycles_witness :
    (x5 ^ 2 = List.formPerm [0, 2, 4, 1, 3] ∧ s5 * x5 * s5⁻¹ = x5 ^ 2 ∧
      (∀ t : Perm (Fin 5), t * x5 * t⁻¹ = x5 ^ 2 → Perm.sign t = -1)) ∧
    (∃ a b : alternatingGroup (Fin 5), (a : Perm (Fin 5)) = x5 ∧
      (b : Perm (Fin 5)) = x5 ^ 2 ∧ ¬ IsConj a b) ∧
    Nat.card {g : Perm (Fin 5) // g.IsCycle ∧ g.supportFinset.card = 5} = 24 ∧
    (∀ g : alternatingGroup (Fin 5),
      ((g : Perm (Fin 5)).IsCycle ∧ (g : Perm (Fin 5)).supportFinset.card = 5) →
      Nat.card {t : alternatingGroup (Fin 5) // IsConj g t} = 12) ∧
    (∀ g : Perm (Fin 5), (g.IsCycle ∧ g.supportFinset.card = 5) →
      ∀ k : Perm (Fin 5), k * g = g * k → (∃ n : ℕ, k = g ^ n) ∧ Perm.sign k = 1) ∧
    (∀ g : Perm (Fin 5), (g ^ 2 = 1 ∨ g ^ 3 = 1) → g ≠ 1 → Perm.sign g = 1 →
      ∃ k : Perm (Fin 5), Perm.sign k = -1 ∧ k * g = g * k) ∧
    ¬ (∀ g t : alternatingGroup (Fin 5),
      ((g : Perm (Fin 5)).IsCycle ∧ (g : Perm (Fin 5)).supportFinset.card = 5) →
      ((t : Perm (Fin 5)).IsCycle ∧ (t : Perm (Fin 5)).supportFinset.card = 5) → IsConj g t) := by
  have hx : x5 ∈ alternatingGroup (Fin 5) := by rw [Perm.mem_alternatingGroup]; decide
  have hx2 : x5 ^ 2 ∈ alternatingGroup (Fin 5) := pow_mem hx 2
  have nc : ¬ IsConj (⟨x5, hx⟩ : alternatingGroup (Fin 5)) ⟨x5 ^ 2, hx2⟩ := by
    intro hc
    obtain ⟨⟨k, hk⟩, e⟩ := isConj_iff.1 hc
    have o := conj_odd k (congrArg Subtype.val e)
    rw [Perm.mem_alternatingGroup, o] at hk
    exact absurd hk (by decide)
  refine ⟨⟨by decide, by decide, conj_odd⟩, ⟨_, _, rfl, rfl, nc⟩, ?_, ?_, ?_, cent_other, ?_⟩
  · rw [Nat.card_congr (Equiv.subtypeEquivRight five_iff), Nat.card_eq_fintype_card]
    decide +kernel
  · intro g hg
    have hg' := (five_iff _).1 hg
    have e : ∀ t : alternatingGroup (Fin 5), IsConj g t ↔ (t : Perm (Fin 5)) ∈
        (Finset.univ.filter fun k : Perm (Fin 5) => Perm.sign k = 1).image
          fun k => k * (g : Perm (Fin 5)) * k⁻¹ := by
      intro t
      rw [isConj_iff, Finset.mem_image]
      constructor
      · rintro ⟨⟨k, hk⟩, e⟩
        exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, congrArg Subtype.val e⟩
      · rintro ⟨k, hk, e⟩
        exact ⟨⟨k, (Finset.mem_filter.1 hk).2⟩, Subtype.ext e⟩
    have even : ∀ y ∈ (Finset.univ.filter fun k : Perm (Fin 5) => Perm.sign k = 1).image
        (fun k => k * (g : Perm (Fin 5)) * k⁻¹), y ∈ alternatingGroup (Fin 5) := by
      intro y hy
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      exact (alternatingGroup.normal (α := Fin 5)).conj_mem _ g.2 k
    rw [Nat.card_congr ((Equiv.subtypeEquivRight e).trans
      (Equiv.subtypeSubtypeEquivSubtype fun {y} hy => even y hy)),
      Nat.card_eq_fintype_card, Fintype.card_coe]
    exact class_twelve _ hg'.1 hg'.2
  · intro g hg k hk
    have hg' := (five_iff _).1 hg
    obtain ⟨⟨n, hn⟩, s⟩ := cent_five g hg'.1 hg'.2 k hk
    exact ⟨⟨n, hn⟩, s⟩
  · intro hall
    exact nc (hall _ _ ((five_iff _).2 (by change x5 ^ 5 = 1 ∧ x5 ≠ 1; decide))
      ((five_iff _).2 (by change (x5 ^ 2) ^ 5 = 1 ∧ x5 ^ 2 ≠ 1; decide)))

/-! ### `GL` against `SL` times scalars -/

section Linear

open Matrix

variable (n : ℕ) (F : Type*) [Field F]

/-- The image of `SL` in `GL`. -/
abbrev SLs : Subgroup (GL (Fin n) F) :=
  (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* GL (Fin n) F).range

/-- The non-zero scalar matrices. -/
abbrev Sc : Subgroup (GL (Fin n) F) := (GeneralLinearGroup.scalar (Fin n)).range

variable {n F}

lemma mem_SLs (g : GL (Fin n) F) : g ∈ SLs n F ↔ (g : Matrix (Fin n) (Fin n) F).det = 1 := by
  constructor
  · rintro ⟨s, rfl⟩; exact s.2
  · intro hg
    exact ⟨⟨g, hg⟩, Units.ext rfl⟩

lemma scalar_val (x : Fˣ) : (GeneralLinearGroup.scalar (Fin n) x : Matrix (Fin n) (Fin n) F) =
    Matrix.scalar (Fin n) (x : F) := rfl

lemma det_sc (x : Fˣ) :
    (GeneralLinearGroup.scalar (Fin n) x : Matrix (Fin n) (Fin n) F).det = (x : F) ^ n := by
  rw [scalar_val, Matrix.scalar_apply, det_diagonal]
  simp

lemma sc_mem_SLs (x : Fˣ) : GeneralLinearGroup.scalar (Fin n) x ∈ SLs n F ↔ x ^ n = 1 := by
  rw [mem_SLs, det_sc, ← Units.val_pow_eq_pow_val, Units.val_eq_one]

lemma sc_inj [NeZero n] : Function.Injective (GeneralLinearGroup.scalar (Fin n) : Fˣ →* _) := by
  intro x y e
  have := congrArg (fun g : GL (Fin n) F => (g : Matrix (Fin n) (Fin n) F) 0 0) e
  exact Units.ext (by simpa [scalar_val] using this)

lemma criterion [Finite F] [NeZero n] :
    (Disjoint (SLs n F) (Sc n F) ∧ SLs n F ⊔ Sc n F = ⊤) ↔
      Nat.gcd n (Nat.card F - 1) = 1 := by
  have hu : Nat.card Fˣ = Nat.card F - 1 := Nat.card_units F
  constructor
  · rintro ⟨hd, -⟩
    by_contra hg
    obtain ⟨g, hg'⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
    set d := Nat.gcd n (Nat.card F - 1) with hd'
    have dn : d ∣ n := Nat.gcd_dvd_left _ _
    have dq : d ∣ Nat.card Fˣ := hu ▸ Nat.gcd_dvd_right _ _
    have pos : 0 < Nat.card Fˣ := Nat.card_pos
    have o : orderOf (g ^ (Nat.card Fˣ / d)) = d := by
      rw [orderOf_pow_of_dvd (by exact (Nat.div_pos (Nat.le_of_dvd pos dq)
        (Nat.pos_of_dvd_of_pos dq pos)).ne') (by rw [hg']; exact Nat.div_dvd_of_dvd dq), hg',
        Nat.div_div_self dq pos.ne']
    have h1 : (g ^ (Nat.card Fˣ / d)) ^ n = 1 :=
      orderOf_dvd_iff_pow_eq_one.1 (o.symm ▸ dn)
    have h2 := Subgroup.disjoint_def.1 hd ((sc_mem_SLs _).2 h1) ⟨_, rfl⟩
    have h3 : g ^ (Nat.card Fˣ / d) = 1 := sc_inj (by rw [h2, map_one])
    rw [h3, orderOf_one] at o
    exact hg o.symm
  · intro hg
    have cop : (Nat.card Fˣ).Coprime n := by
      rw [hu]; exact Nat.coprime_comm.1 hg
    constructor
    · rw [Subgroup.disjoint_def]
      rintro _ h1 ⟨x, rfl⟩
      rw [sc_mem_SLs] at h1
      have : x = 1 := by
        have := (powCoprime cop).injective (show x ^ n = (1 : Fˣ) ^ n by rw [h1, one_pow])
        exact this
      rw [this, map_one]
    · rw [eq_top_iff]
      intro g _
      obtain ⟨x, hx⟩ := (powCoprime cop).surjective (GeneralLinearGroup.det g)
      have hx' : x ^ n = GeneralLinearGroup.det g := hx
      have h1 : g * (GeneralLinearGroup.scalar (Fin n) x)⁻¹ ∈ SLs n F := by
        rw [mem_SLs]
        have : GeneralLinearGroup.det (g * (GeneralLinearGroup.scalar (Fin n) x)⁻¹) = 1 := by
          have s : GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) x) = x ^ n :=
            Units.ext (by rw [GeneralLinearGroup.val_det_apply, det_sc, Units.val_pow_eq_pow_val])
          rw [map_mul, map_inv, s, hx', mul_inv_cancel]
        exact congrArg Units.val this
      have := Subgroup.mul_mem_sup h1 (show GeneralLinearGroup.scalar (Fin n) x ∈ Sc n F from ⟨x, rfl⟩)
      simpa using this

/-- A matrix in `GL_2` commuting with everything is scalar. -/
lemma center_two (z : GL (Fin 2) F) (hz : z ∈ Subgroup.center (GL (Fin 2) F)) :
    ∃ x : Fˣ, z = GeneralLinearGroup.scalar (Fin 2) x := by
  rw [Subgroup.mem_center_iff] at hz
  have h1 := congrArg Units.val (hz (GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1]
    (by simp [det_fin_two])))
  have h2 := congrArg Units.val (hz (GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1]
    (by simp [det_fin_two])))
  have a1 := congrFun (congrFun h1 0) 0
  have a2 := congrFun (congrFun h1 0) 1
  have a3 := congrFun (congrFun h2 0) 0
  simp [GeneralLinearGroup.mkOfDetNeZero, Matrix.mul_apply, Fin.sum_univ_two] at a1 a2 a3
  set M : Matrix (Fin 2) (Fin 2) F := (z : Matrix (Fin 2) (Fin 2) F) with hM
  have c : M 1 0 = 0 := a1
  have b : M 0 1 = 0 := a3
  have d : M 1 1 = M 0 0 := by linear_combination a2
  have det : M.det ≠ 0 := by
    rw [hM]; exact (GeneralLinearGroup.det z).ne_zero
  have a0 : M 0 0 ≠ 0 := by
    intro e
    apply det
    rw [det_fin_two, e, b]
    ring
  refine ⟨Units.mk0 _ a0, Units.ext ?_⟩
  rw [scalar_val, ← hM]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b, c, d]

end Linear

abbrev F3 := ZMod 3

/-- grp.zoo.false-gl-is-sl-times-scalars.witness -/
theorem gl_sl_scalars_witness :
    (∀ x : F3ˣ, x = 1 ∨ x = -1) ∧
    (Matrix.det (-1 : Matrix (Fin 2) (Fin 2) F3) = 1 ∧ Sc 2 F3 ≤ SLs 2 F3 ∧
      SLs 2 F3 ⊔ Sc 2 F3 = SLs 2 F3 ∧ Nat.card (SLs 2 F3) = 24 ∧
      Nat.card (GL (Fin 2) F3) = 48 ∧
      (∀ g, g ∈ SLs 2 F3 ⊓ Sc 2 F3 ↔ g = 1 ∨ g = -1) ∧ (-1 : GL (Fin 2) F3) ≠ 1 ∧
      (∀ x : F3ˣ, x ^ 2 = 1) ∧
      (∀ s : Sc 2 F3, ((s : GL (Fin 2) F3) : Matrix (Fin 2) (Fin 2) F3).det ≠ -1)) ∧
    (∀ (F : Type) [Field F] (n : ℕ) (x : Fˣ),
      (Matrix.GeneralLinearGroup.scalar (Fin n) x ∈ SLs n F ↔ x ^ n = 1) ∧
      (Matrix.GeneralLinearGroup.scalar (Fin n) x :
        Matrix (Fin n) (Fin n) F).det = (x : F) ^ n) ∧
    (∀ (F : Type) [Field F] [Finite F] (n : ℕ) [NeZero n],
      (Disjoint (SLs n F) (Sc n F) ∧ SLs n F ⊔ Sc n F = ⊤) ↔
        Nat.gcd n (Nat.card F - 1) = 1) ∧
    ¬ Nonempty (GL (Fin 2) F3 ≃* Matrix.SpecialLinearGroup (Fin 2) F3 × Multiplicative (ZMod 2)) ∧
    ¬ (∀ (F : Type) [Field F] (n : ℕ), 0 < n →
      Disjoint (SLs n F) (Sc n F) ∧ SLs n F ⊔ Sc n F = ⊤) := by
  have units : ∀ x : F3ˣ, x = 1 ∨ x = -1 := by decide
  have sq : ∀ x : F3ˣ, x ^ 2 = 1 := by decide
  have le : Sc 2 F3 ≤ SLs 2 F3 := by
    rintro _ ⟨x, rfl⟩
    exact (sc_mem_SLs x).2 (sq x)
  have cSL : Nat.card (SLs 2 F3) = 24 := by
    have inj : Function.Injective (Matrix.SpecialLinearGroup.toGL :
        Matrix.SpecialLinearGroup (Fin 2) F3 →* GL (Fin 2) F3) := by
      intro a b e
      exact Subtype.ext (congrArg Units.val e)
    rw [← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_eq_fintype_card]
    decide +kernel
  have cGL : Nat.card (GL (Fin 2) F3) = 48 := by
    rw [Matrix.card_GL_field]
    simp [Fin.prod_univ_two]
  have mone : Matrix.GeneralLinearGroup.scalar (Fin 2) (-1 : F3ˣ) = (-1 : GL (Fin 2) F3) := by
    refine Units.ext ?_
    rw [scalar_val]
    change Matrix.scalar (Fin 2) (-1 : F3) = -1
    rw [map_neg, map_one]
  have mne : (-1 : GL (Fin 2) F3) ≠ 1 := by
    intro e
    have := congrArg (fun g : GL (Fin 2) F3 => (g : Matrix (Fin 2) (Fin 2) F3) 0 0) e
    revert this
    change (-1 : Matrix (Fin 2) (Fin 2) F3) 0 0 = (1 : Matrix (Fin 2) (Fin 2) F3) 0 0 → False
    decide
  have inter : ∀ g, g ∈ SLs 2 F3 ⊓ Sc 2 F3 ↔ g = 1 ∨ g = -1 := by
    intro g
    rw [inf_eq_right.2 le]
    constructor
    · rintro ⟨x, rfl⟩
      rcases units x with rfl | rfl
      · exact .inl (map_one _)
      · exact .inr mone
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact ⟨-1, mone⟩
  refine ⟨units, ⟨by decide, le, sup_eq_left.2 le, cSL, cGL, inter, mne, sq, ?_⟩,
    fun F _ n x => ⟨sc_mem_SLs x, det_sc x⟩, fun F _ _ n _ => criterion, ?_, ?_⟩
  · rintro ⟨s, hs⟩
    change (s : Matrix (Fin 2) (Fin 2) F3).det ≠ -1
    rw [(mem_SLs s).1 (le hs)]
    decide
  · rintro ⟨e⟩
    have neg : ∃ m : Matrix.SpecialLinearGroup (Fin 2) F3, m ≠ 1 ∧ m ∈ Subgroup.center _ := by
      refine ⟨⟨-1, by simp [Matrix.det_neg]⟩, ?_, ?_⟩
      · intro h
        have := congrArg (fun a : Matrix.SpecialLinearGroup (Fin 2) F3 => a.1 0 0) h
        revert this; decide
      · refine Subgroup.mem_center_iff.2 fun a => ?_
        refine Subtype.ext ?_
        change a.1 * -1 = -1 * a.1
        rw [mul_neg, neg_mul, mul_one, one_mul]
    obtain ⟨m, hm, hc⟩ := neg
    have img : ∀ y : Matrix.SpecialLinearGroup (Fin 2) F3 × Multiplicative (ZMod 2),
        y ∈ Subgroup.center _ → e.symm y = 1 ∨ e.symm y = -1 := by
      intro y hy
      have : e.symm y ∈ Subgroup.center (GL (Fin 2) F3) := by
        rw [Subgroup.mem_center_iff] at hy ⊢
        intro g
        apply e.injective
        rw [map_mul, map_mul, e.apply_symm_apply]
        exact hy (e g)
      obtain ⟨x, hx⟩ := center_two _ this
      rcases units x with rfl | rfl
      · exact .inl (hx.trans (map_one _))
      · exact .inr (hx.trans mone)
    let t : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have ht : t ≠ 1 := by decide
    have c1 : ((m, 1) : _ × Multiplicative (ZMod 2)) ∈ Subgroup.center _ := by
      rw [Subgroup.center_prod]
      exact ⟨hc, one_mem _⟩
    have c2 : ((1, t) : Matrix.SpecialLinearGroup (Fin 2) F3 × _) ∈ Subgroup.center _ := by
      rw [Subgroup.center_prod]
      exact ⟨one_mem _, by rw [SetLike.mem_coe, CommGroup.center_eq_top]; trivial⟩
    have ne1 : e.symm (m, 1) ≠ 1 := by
      intro h
      have := e.symm.injective (h.trans (map_one e.symm).symm)
      exact hm (congrArg Prod.fst this)
    have ne2 : e.symm (1, t) ≠ 1 := by
      intro h
      have := e.symm.injective (h.trans (map_one e.symm).symm)
      exact ht (congrArg Prod.snd this)
    have a := (img _ c1).resolve_left ne1
    have b := (img _ c2).resolve_left ne2
    have := e.symm.injective (a.trans b.symm)
    exact hm (congrArg Prod.fst this)
  · intro hall
    have := (criterion (n := 2) (F := F3)).1 (hall F3 2 two_pos)
    rw [Nat.card_zmod] at this
    exact absurd this (by decide)

/-! ### Involutions -/

open DihedralGroup

/-- grp.zoo.false-group-generated-by-involutions-is-abelian.witness -/
theorem involutions_witness :
    (Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 3)) = ⊤ ∧
      orderOf (sr 0 : DihedralGroup 3) = 2 ∧ orderOf (sr 1 : DihedralGroup 3) = 2 ∧
      (sr 0 * sr 1 : DihedralGroup 3) = r 1 ∧ (sr 1 * sr 0 : DihedralGroup 3) = (r 1)⁻¹ ∧
      (r 1 : DihedralGroup 3) ≠ (r 1)⁻¹) ∧
    (∀ n : ℕ, 0 < n → ∃ (G : Type) (_ : Group G) (a b : G),
      orderOf a = 2 ∧ orderOf b = 2 ∧ orderOf (a * b) = n) ∧
    (∀ (G : Type) [Group G] (x y : G), orderOf x = 2 → orderOf y = 2 →
      (orderOf (x * y) ≤ 2 ∧ 0 < orderOf (x * y) ↔ x * y = y * x)) ∧
    ¬ (∀ (G : Type) [Group G] (S : Set G), Subgroup.closure S = ⊤ → (∀ s ∈ S, orderOf s = 2) →
      ∀ a b : G, a * b = b * a) := by
  have gen : Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 3)) = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have a : (sr 0 : DihedralGroup 3) ∈ Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 3)) :=
      Subgroup.subset_closure (by simp)
    have b : (sr 1 : DihedralGroup 3) ∈ Subgroup.closure ({sr 0, sr 1} : Set (DihedralGroup 3)) :=
      Subgroup.subset_closure (by simp)
    have cases : ∀ g : DihedralGroup 3, g = 1 ∨ g = sr 0 * sr 1 ∨ g = sr 1 * sr 0 ∨
        g = sr 0 ∨ g = sr 1 ∨ g = sr 0 * sr 1 * sr 0 := by decide
    rcases cases g with h | h | h | h | h | h <;> rw [h]
    exacts [one_mem _, mul_mem a b, mul_mem b a, a, b, mul_mem (mul_mem a b) a]
  have ne : (sr 0 * sr 1 : DihedralGroup 3) ≠ sr 1 * sr 0 := by decide
  refine ⟨⟨gen, orderOf_sr _, orderOf_sr _, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · intro n _
    refine ⟨DihedralGroup n, inferInstance, sr 0, sr 1, orderOf_sr _, orderOf_sr _, ?_⟩
    rw [sr_mul_sr, sub_zero, orderOf_r_one]
  · intro G _ x y hx hy
    have xx : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← pow_two, ← hx, pow_orderOf_eq_one])
    have yy : y⁻¹ = y := inv_eq_of_mul_eq_one_right (by rw [← pow_two, ← hy, pow_orderOf_eq_one])
    have key : (x * y) ^ 2 = 1 ↔ x * y = y * x := by
      rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, xx, yy]
    rw [← key]
    constructor
    · rintro ⟨h1, h2⟩
      apply orderOf_dvd_iff_pow_eq_one.1
      have : orderOf (x * y) = 1 ∨ orderOf (x * y) = 2 := by omega
      rcases this with h | h <;> rw [h]
      exact one_dvd _
    · intro h
      exact ⟨orderOf_le_of_pow_eq_one two_pos h,
        orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h⟩)⟩
  · intro hall
    refine ne (hall (DihedralGroup 3) {sr 0, sr 1} gen ?_ _ _)
    rintro s (rfl | rfl)
    exacts [orderOf_sr _, orderOf_sr _]

/-! ### Central involutions -/

lemma exists_odd_involution_class (G : Type) [Group G] [Finite G] (he : Even (Nat.card G)) :
    ∃ x : G, orderOf x = 2 ∧ Odd (Nat.card {y : G // IsConj x y}) := by
  classical
  have := Fintype.ofFinite G
  set S := Finset.univ.filter fun x : G => orderOf x = 2 with hS
  have odd : Odd S.card := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    -- the elements different from their inverse pair off
    have pairs : Even (Finset.univ.filter fun x : G => ¬ x⁻¹ = x).card := by
      rw [← ZMod.natCast_eq_zero_iff_even, Finset.card_eq_sum_ones]
      push_cast
      refine Finset.sum_involution (fun x _ => x⁻¹) (fun _ _ => CharTwo.add_self_eq_zero _) ?_ ?_ ?_
      · intro a ha _
        exact (Finset.mem_filter.1 ha).2
      · intro a ha
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [inv_inv]
        exact fun e => (Finset.mem_filter.1 ha).2 e.symm
      · intro a _
        exact inv_inv a
    have fix : (Finset.univ.filter fun x : G => x⁻¹ = x) = insert 1 S := by
      ext x
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      rw [inv_eq_iff_mul_eq_one, ← pow_two]
      constructor
      · intro h
        by_cases hx : x = 1
        · exact .inl hx
        · exact .inr (orderOf_eq_prime h hx)
      · rintro (rfl | h)
        · exact one_pow _
        · rw [← h, pow_orderOf_eq_one]
    have one : (1 : G) ∉ S := by simp [hS]
    have tot := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun x : G => x⁻¹ = x)
    rw [fix, Finset.card_insert_of_notMem one, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at tot
    rw [Nat.even_iff] at he pairs
    rw [Nat.odd_iff]
    omega
  have sum := Finset.card_eq_sum_card_image (ConjClasses.mk : G → ConjClasses G) S
  have : ∃ c ∈ S.image ConjClasses.mk, Odd (S.filter fun x => ConjClasses.mk x = c).card := by
    by_contra h
    push Not at h
    have : Even S.card := by
      rw [sum]
      exact Finset.even_sum _ h
    exact (Nat.not_even_iff_odd.2 odd) this
  obtain ⟨c, hc, ho⟩ := this
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
  have ox : orderOf x = 2 := (Finset.mem_filter.1 hx).2
  refine ⟨x, ox, ?_⟩
  have e : (S.filter fun y => ConjClasses.mk y = ConjClasses.mk x) =
      Finset.univ.filter fun y => IsConj x y := by
    ext y
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and,
      ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · exact fun h => h.2.symm
    · intro h
      refine ⟨?_, h.symm⟩
      obtain ⟨k, rfl⟩ := isConj_iff.1 h
      rw [← ox]
      exact orderOf_injective (MulAut.conj k).toMonoidHom (MulAut.conj k).injective x
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← e]
  exact ho

lemma dn_two {n : ℕ} (hn : Odd n) (i : ZMod n) (h : i + i = 0) : i = 0 := by
  have u : IsUnit (2 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hn)
    simpa using this
  apply u.mul_left_cancel
  rw [mul_zero, two_mul, h]

lemma dn_involutions {n : ℕ} (hn : Odd n) (g : DihedralGroup n) :
    orderOf g = 2 ↔ ∃ i, g = sr i := by
  constructor
  · intro hg
    cases g with
    | r i =>
      have h := pow_orderOf_eq_one (r i)
      rw [hg, pow_two, r_mul_r, DihedralGroup.one_def] at h
      have := dn_two hn i (r.inj h)
      rw [this, ← DihedralGroup.one_def, orderOf_one] at hg
      omega
    | sr i => exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact orderOf_sr i

lemma dn_conj {n : ℕ} (hn : Odd n) (i j : ZMod n) : IsConj (sr i) (sr j) := by
  have u : IsUnit (2 : ZMod n) := by
    have := (ZMod.isUnit_iff_coprime 2 n).2 (Nat.coprime_two_left.2 hn)
    simpa using this
  obtain ⟨k, hk⟩ := u.dvd (a := i - j)
  refine isConj_iff.2 ⟨r k, ?_⟩
  rw [inv_r, r_mul_sr, sr_mul_r, sr.injEq]
  linear_combination hk

lemma dn_center {n : ℕ} (hn : Odd n) (h3 : 3 ≤ n) : Subgroup.center (DihedralGroup n) = ⊥ := by
  rw [eq_bot_iff]
  intro z hz
  rw [Subgroup.mem_bot]
  rw [Subgroup.mem_center_iff] at hz
  cases z with
  | r i =>
    have h := hz (sr 0)
    rw [sr_mul_r, r_mul_sr, sr.injEq, zero_add, zero_sub] at h
    rw [dn_two hn i (by linear_combination h), ← DihedralGroup.one_def]
  | sr i =>
    exfalso
    have h := hz (r 1)
    rw [r_mul_sr, sr_mul_r, sr.injEq] at h
    have two : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination -h
    have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 two)
    omega

/-- grp.zoo.false-group-of-even-order-has-a-central-involution.witness -/
theorem central_involution_witness :
    (Nat.card (DihedralGroup 3) = 6) ∧
    (∀ n : ℕ, Odd n → 3 ≤ n →
      (∀ g : DihedralGroup n, orderOf g = 2 ↔ ∃ i, g = sr i) ∧
      Nat.card {g : DihedralGroup n // orderOf g = 2} = n ∧
      (∀ g : DihedralGroup n, orderOf g = 2 →
        ∀ y, IsConj g y ↔ orderOf y = 2) ∧
      Subgroup.center (DihedralGroup n) = ⊥) ∧
    (∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) →
      ∃ x : G, orderOf x = 2 ∧ Odd (Nat.card {y : G // IsConj x y})) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) →
      ∃ z ∈ Subgroup.center G, orderOf z = 2) := by
  have order_conj : ∀ (n : ℕ) (g y : DihedralGroup n), IsConj g y → orderOf y = orderOf g := by
    intro n g y h
    obtain ⟨k, rfl⟩ := isConj_iff.1 h
    exact orderOf_injective (MulAut.conj k).toMonoidHom (MulAut.conj k).injective g
  refine ⟨by rw [DihedralGroup.nat_card], ?_, exists_odd_involution_class, ?_⟩
  · intro n hn h3
    refine ⟨dn_involutions hn, ?_, ?_, dn_center hn h3⟩
    · have e : Function.Bijective (fun i : ZMod n =>
          (⟨sr i, orderOf_sr i⟩ : {g : DihedralGroup n // orderOf g = 2})) := by
        constructor
        · intro i j h
          exact sr.inj (congrArg Subtype.val h)
        · rintro ⟨g, hg⟩
          obtain ⟨i, rfl⟩ := (dn_involutions hn g).1 hg
          exact ⟨i, rfl⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ e), Nat.card_zmod]
    · intro g hg y
      constructor
      · intro h
        rw [order_conj n g y h, hg]
      · intro hy
        obtain ⟨i, rfl⟩ := (dn_involutions hn g).1 hg
        obtain ⟨j, rfl⟩ := (dn_involutions hn y).1 hy
        exact dn_conj hn i j
  · intro hall
    obtain ⟨z, hz, ho⟩ := hall (DihedralGroup 3) (by rw [DihedralGroup.nat_card]; decide)
    rw [dn_center (by decide) le_rfl, Subgroup.mem_bot] at hz
    rw [hz, orderOf_one] at ho
    omega

/-! ### Hamming weight -/

def wt {n : ℕ} (u : Fin n → ZMod 2) : ℕ := (Finset.univ.filter fun i => u i = 1).card

lemma wt_sum {n : ℕ} (u : Fin n → ZMod 2) : wt u = ∑ i, (u i).val := by
  have e : ∀ a : ZMod 2, a.val = if a = 1 then 1 else 0 := by decide
  rw [wt, Finset.card_filter]
  exact Finset.sum_congr rfl fun i _ => (e (u i)).symm

lemma wt_add {n : ℕ} (u v : Fin n → ZMod 2) : wt (u + v) + 2 * wt (u * v) = wt u + wt v := by
  have e : ∀ a b : ZMod 2, (a + b).val + 2 * (a * b).val = a.val + b.val := by decide
  simp only [wt_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => e (u i) (v i)

/-- grp.zoo.false-hamming-weight-is-a-homomorphism.witness -/
theorem hamming_weight_witness :
    ((![1] + ![1] : Fin 1 → ZMod 2) = 0 ∧ wt (![1] + ![1] : Fin 1 → ZMod 2) = 0 ∧
      wt (![1] : Fin 1 → ZMod 2) + wt (![1] : Fin 1 → ZMod 2) = 2) ∧
    (∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℤ), (∀ u v, f (u + v) = f u + f v) → ∀ u, f u = 0) ∧
    (∀ (n : ℕ) (u v : Fin n → ZMod 2),
      (wt (u + v) : ℤ) = wt u + wt v - 2 * wt (u * v) ∧
      (wt (u + v) = wt u + wt v ↔ ∀ i, ¬ (u i = 1 ∧ v i = 1)) ∧
      wt (u + v) % 2 = (wt u + wt v) % 2) ∧
    ¬ (∀ (n : ℕ) (u v : Fin n → ZMod 2), wt (u + v) = wt u + wt v) := by
  have ex : (![1] + ![1] : Fin 1 → ZMod 2) = 0 ∧ wt (![1] + ![1] : Fin 1 → ZMod 2) = 0 ∧
      wt (![1] : Fin 1 → ZMod 2) + wt (![1] : Fin 1 → ZMod 2) = 2 := by
    refine ⟨by decide, by decide, by decide⟩
  refine ⟨ex, ?_, ?_, ?_⟩
  · intro n f hf u
    have z : f 0 = 0 := by
      have := hf 0 0
      rw [add_zero] at this
      omega
    have uu : u + u = 0 := by
      funext i
      have e : ∀ a : ZMod 2, a + a = 0 := by decide
      exact e (u i)
    have := hf u u
    rw [uu, z] at this
    omega
  · intro n u v
    have h := wt_add u v
    refine ⟨by omega, ?_, by omega⟩
    have e : ∀ a b : ZMod 2, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
    have z : wt (u * v) = 0 ↔ ∀ i, ¬ (u i = 1 ∧ v i = 1) := by
      rw [wt, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      simp only [Finset.mem_univ, true_implies, Pi.mul_apply, e]
    rw [← z]
    omega
  · intro hall
    have := hall 1 ![1] ![1]
    rw [ex.2.1, ex.2.2] at this
    omega

end Arche.Lessons.Sol.L8.B2
