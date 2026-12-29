import Mathlib

/-! Certificates for worked solutions: `bezout-on-exponents.08-15`. -/

namespace Arche.Lessons.Sol.L8.B49

open Equiv

/-! ### 08: powers of a permutation -/

set_option maxRecDepth 8000

def sigma : Perm (Fin 8) := c[0, 1, 2, 3, 4] * c[5, 6, 7]

lemma pow_840 (τ : Perm (Fin 8)) : τ ^ 840 = 1 := by
  apply orderOf_dvd_iff_pow_eq_one.mp
  rw [← Perm.lcm_cycleType]
  apply Multiset.lcm_dvd.mpr
  intro n hn
  have h2 := Perm.two_le_of_mem_cycleType hn
  have h8 : n ≤ 8 := by
    have h := Perm.le_card_supportFinset_of_mem_cycleType hn
    have h' := Finset.card_le_univ τ.supportFinset
    simp at h'
    omega
  interval_cases n <;> norm_num

/-- `x.tech.bezout-on-exponents.08.solution`. -/
theorem powers_of_sigma :
    orderOf sigma = 15 ∧ (sigma ^ 8) ^ 2 = sigma ∧
      sigma ^ 8 = c[0, 1, 2, 3, 4] ^ 3 * c[5, 6, 7] ^ 2 ∧
      sigma ^ 8 = c[0, 3, 1, 4, 2] * c[5, 7, 6] ∧
      (∃ τ : Perm (Fin 8), τ ^ 2 = sigma) ∧ ¬ ∃ τ : Perm (Fin 8), τ ^ 3 = sigma := by
  have h15 : sigma ^ 15 = 1 := by decide
  have h5 : sigma ^ 5 ≠ 1 := by decide
  have h3 : sigma ^ 3 ≠ 1 := by decide
  have h10 : sigma ^ 10 ≠ 1 := by decide
  have hsq : (sigma ^ 8) ^ 2 = sigma := by decide
  refine ⟨?_, hsq, by decide, by decide, ⟨_, hsq⟩, ?_⟩
  · rw [orderOf_eq_iff (by norm_num)]
    refine ⟨h15, fun m hm h0 h => ?_⟩
    have key : ∀ m < 15, 0 < m → sigma ^ m ≠ 1 := by decide
    exact key m hm h0 h
  · rintro ⟨τ, hτ⟩
    apply h10
    have h : sigma ^ 280 = 1 := by
      rw [← hτ, ← pow_mul]
      exact pow_840 τ
    rwa [show 280 = 15 * 18 + 10 from rfl, pow_add, pow_mul, h15, one_pow, one_mul] at h

/-! ### 09: product of all elements of an abelian group of odd order -/

/-- `x.tech.bezout-on-exponents.09.solution`. -/
theorem prod_univ_of_odd {A : Type*} [CommGroup A] [Fintype A] (hodd : Odd (Fintype.card A)) :
    (∀ x : A, x = x⁻¹ → x = 1) ∧ Function.Bijective (fun x : A => x ^ 2) ∧
      (∏ x : A, x) = (∏ x : A, x) ^ 2 ∧ (∏ x : A, x) = 1 := by
  obtain ⟨m, hm⟩ := hodd
  have hroot : ∀ x : A, (x ^ 2) ^ (m + 1) = x := by
    intro x
    rw [← pow_mul, show 2 * (m + 1) = Fintype.card A + 1 by omega, pow_succ, pow_card_eq_one,
      one_mul]
  have hinj : Function.Injective (fun x : A => x ^ 2) := by
    intro x y h
    simp only at h
    rw [← hroot x, ← hroot y, h]
  have hbij := Finite.injective_iff_bijective.mp hinj
  have hinv : ∀ x : A, x = x⁻¹ → x = 1 := by
    intro x hx
    have h2 : x ^ 2 = 1 := by
      rw [pow_two]
      nth_rewrite 2 [hx]
      exact mul_inv_cancel x
    rw [← hroot x, h2, one_pow]
  have hP : (∏ x : A, x) = 1 :=
    Finset.prod_involution (fun x _ => x⁻¹) (fun x _ => mul_inv_cancel x)
      (fun x _ hx h => hx (hinv x h.symm)) (fun x _ => Finset.mem_univ _)
      (fun x _ => inv_inv x)
  refine ⟨hinv, hbij, ?_, hP⟩
  rw [← Finset.prod_pow]
  exact (Fintype.prod_bijective (fun x : A => x ^ 2) hbij (fun x => x ^ 2) id
    (fun _ => rfl)).symm

/-! ### 10: an invariant complement of the constant line -/

def t (F : Type*) [Field F] : (Fin 3 → F) →ₗ[F] (Fin 3 → F) :=
  LinearMap.funLeft F F ![2, 0, 1]

def s (F : Type*) [Field F] : (Fin 3 → F) →ₗ[F] F :=
  (LinearMap.proj 0 : (Fin 3 → F) →ₗ[F] F) + LinearMap.proj 1 + LinearMap.proj 2

def L (F : Type*) [Field F] : Submodule F (Fin 3 → F) := Submodule.span F {fun _ => 1}

lemma t_apply {F : Type*} [Field F] (x : Fin 3 → F) : t F x = ![x 2, x 0, x 1] := by
  funext i; fin_cases i <;> rfl

lemma s_apply {F : Type*} [Field F] (x : Fin 3 → F) : s F x = x 0 + x 1 + x 2 := by simp [s]

lemma mem_L {F : Type*} [Field F] (x : Fin 3 → F) : x ∈ L F ↔ ∃ c : F, x = fun _ => c := by
  unfold L
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, by funext i; simp⟩
  · rintro ⟨c, rfl⟩; exact ⟨c, by funext i; simp⟩

/-- `x.tech.bezout-on-exponents.10.solution`. -/
theorem invariant_complement :
    ((∀ x ∈ L ℚ, t ℚ x ∈ L ℚ) ∧
      (∃ π : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ),
        (∀ x, π x = (3 : ℚ)⁻¹ • (x + t ℚ x + t ℚ (t ℚ x))) ∧
        (∀ x, π x = fun _ => s ℚ x / 3) ∧ (∀ x, π (t ℚ x) = t ℚ (π x)) ∧
        LinearMap.range π = L ℚ ∧ (∀ x ∈ L ℚ, π x = x) ∧
        LinearMap.ker π = LinearMap.ker (s ℚ)) ∧
      (∀ x ∈ LinearMap.ker (s ℚ), t ℚ x ∈ LinearMap.ker (s ℚ)) ∧
      IsCompl (L ℚ) (LinearMap.ker (s ℚ))) ∧
    ((∀ x : Fin 3 → ZMod 3,
        (t (ZMod 3) - 1) ((t (ZMod 3) - 1) x) = fun _ => s (ZMod 3) x) ∧
      (∀ U : Submodule (ZMod 3) (Fin 3 → ZMod 3), (∀ x ∈ U, t (ZMod 3) x ∈ U) →
        U ⊓ L (ZMod 3) = ⊥ → Module.finrank (ZMod 3) U = 2 → False) ∧
      ¬ ∃ U : Submodule (ZMod 3) (Fin 3 → ZMod 3), (∀ x ∈ U, t (ZMod 3) x ∈ U) ∧
        IsCompl (L (ZMod 3)) U) := by
  have hs : ∀ x : Fin 3 → ℚ, s ℚ (t ℚ x) = s ℚ x := by
    intro x; simp [s_apply, t_apply]; ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨c, rfl⟩ := (mem_L x).mp hx
    exact (mem_L _).mpr ⟨c, by rw [t_apply]; funext i; fin_cases i <;> rfl⟩
  · let π : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
      (3 : ℚ)⁻¹ • (LinearMap.id + t ℚ + (t ℚ).comp (t ℚ))
    have hπ : ∀ x, π x = fun _ => s ℚ x / 3 := by
      intro x
      funext i
      fin_cases i <;> simp [π, t_apply, s_apply, Matrix.vecHead, Matrix.vecTail] <;> ring
    have hfix : ∀ x ∈ L ℚ, π x = x := by
      intro x hx
      obtain ⟨c, rfl⟩ := (mem_L x).mp hx
      rw [hπ]
      funext i
      simp [s_apply]; ring
    refine ⟨π, fun x => rfl, hπ, ?_, ?_, hfix, ?_⟩
    · intro x
      rw [hπ, hπ, hs, t_apply]
      funext i; fin_cases i <;> rfl
    · apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact (mem_L _).mpr ⟨_, hπ x⟩
      · intro x hx
        exact ⟨x, hfix x hx⟩
    · ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker, hπ]
      constructor
      · intro h
        have := congrFun h 0
        simpa using this
      · intro h
        funext i; simp [h]
  · intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hs, hx]
  · constructor
    · rw [Submodule.disjoint_def]
      intro x hx hk
      obtain ⟨c, rfl⟩ := (mem_L x).mp hx
      rw [LinearMap.mem_ker, s_apply] at hk
      have : c = 0 := by linarith
      funext i; simp [this]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨fun _ => s ℚ x / 3, (mem_L _).mpr ⟨_, rfl⟩, x - fun _ => s ℚ x / 3, ?_, by simp⟩
      rw [LinearMap.mem_ker, s_apply, s_apply]
      simp; ring
  · have h3 : (3 : ZMod 3) = 0 := by decide
    have hD : ∀ x : Fin 3 → ZMod 3,
        (t (ZMod 3) - 1) ((t (ZMod 3) - 1) x) = fun _ => s (ZMod 3) x := by
      have key : ∀ x : Fin 3 → ZMod 3,
          (![(![x 2, x 0, x 1] - x) 2, (![x 2, x 0, x 1] - x) 0, (![x 2, x 0, x 1] - x) 1]
            - (![x 2, x 0, x 1] - x)) = fun _ => x 0 + x 1 + x 2 := by decide
      intro x
      simp only [LinearMap.sub_apply, one_apply_eq_self, t_apply, s_apply]
      exact key x
    have hU : ∀ U : Submodule (ZMod 3) (Fin 3 → ZMod 3), (∀ x ∈ U, t (ZMod 3) x ∈ U) →
        U ⊓ L (ZMod 3) = ⊥ → U ≤ LinearMap.ker (s (ZMod 3)) := by
      intro U hinv hbot u hu
      have hDU : ∀ x ∈ U, (t (ZMod 3) - 1) x ∈ U := fun x hx => U.sub_mem (hinv x hx) hx
      have h2 := hDU _ (hDU u hu)
      rw [hD] at h2
      have h0 : (fun _ : Fin 3 => s (ZMod 3) u) ∈ U ⊓ L (ZMod 3) :=
        ⟨h2, (mem_L _).mpr ⟨_, rfl⟩⟩
      rw [hbot, Submodule.mem_bot] at h0
      exact congrFun h0 0
    have hone : (fun _ : Fin 3 => (1 : ZMod 3)) ∈ LinearMap.ker (s (ZMod 3)) := by
      rw [LinearMap.mem_ker, s_apply]; decide
    refine ⟨hD, ?_, ?_⟩
    · intro U hinv hbot hdim
      have hsur : Function.Surjective (s (ZMod 3)) := by
        intro c
        exact ⟨![c, 0, 0], by simp [s_apply]⟩
      have hk : Module.finrank (ZMod 3) (LinearMap.ker (s (ZMod 3))) = 2 := by
        have h := LinearMap.finrank_range_add_finrank_ker (s (ZMod 3))
        rw [LinearMap.range_eq_top.mpr hsur, finrank_top, Module.finrank_self,
          Module.finrank_fin_fun] at h
        omega
      have he : U = LinearMap.ker (s (ZMod 3)) :=
        Submodule.eq_of_le_of_finrank_eq (hU U hinv hbot) (by rw [hdim, hk])
      have h0 : (fun _ : Fin 3 => (1 : ZMod 3)) ∈ U ⊓ L (ZMod 3) :=
        ⟨he ▸ hone, (mem_L _).mpr ⟨_, rfl⟩⟩
      rw [hbot, Submodule.mem_bot] at h0
      exact one_ne_zero (congrFun h0 0)
    · rintro ⟨U, hinv, hc⟩
      have hle := hU U hinv (by rw [inf_comm]; exact hc.inf_eq_bot)
      have htop : (![1, 0, 0] : Fin 3 → ZMod 3) ∈ L (ZMod 3) ⊔ U := by
        rw [hc.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
      obtain ⟨c, rfl⟩ := (mem_L a).mp ha
      have h := congrArg (s (ZMod 3)) hab
      rw [map_add, LinearMap.mem_ker.mp (hle hb), add_zero, s_apply, s_apply] at h
      have hc3 : c + c + c = 0 := by
        have : c + c + c = 3 * c := by ring
        rw [this, h3, zero_mul]
      simp [hc3] at h

/-! ### 11: subgroups of a product of groups of coprime orders -/

abbrev C2 := Multiplicative (ZMod 2)

def diag : Subgroup (C2 × C2) where
  carrier := {p | p.1 = p.2}
  one_mem' := rfl
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_mul, Prod.snd_mul] at *
    rw [ha, hb]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Prod.fst_inv, Prod.snd_inv] at *
    rw [ha]

/-- `x.tech.bezout-on-exponents.11.solution`. -/
theorem subgroups_of_coprime_product :
    (∀ (G H : Type*) [Group G] [Group H] [Finite G] [Finite H],
      Nat.Coprime (Nat.card G) (Nat.card H) → ∀ S : Subgroup (G × H),
        S = (S.map (MonoidHom.fst G H)).prod (S.map (MonoidHom.snd G H))) ∧
    (diag.map (MonoidHom.fst C2 C2) = ⊤ ∧ diag.map (MonoidHom.snd C2 C2) = ⊤ ∧ diag ≠ ⊤ ∧
      ¬ ∃ A B : Subgroup C2, diag = A.prod B) := by
  constructor
  · intro G H _ _ _ _ hco S
    apply le_antisymm
    · intro p hp
      exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    · rintro ⟨a, b⟩ ⟨⟨⟨a', h⟩, hah, rfl⟩, ⟨⟨g, b'⟩, hgb, rfl⟩⟩
      obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime hco
      have hG : ∀ g : G, g ^ (u * (Nat.card G : ℤ)) = 1 := fun g => by
        rw [mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
      have hH : ∀ h : H, h ^ (v * (Nat.card H : ℤ)) = 1 := fun h => by
        rw [mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
      have h1 : (a', h) ^ (v * (Nat.card H : ℤ)) = (a', 1) := by
        refine Prod.ext ?_ (hH h)
        show a' ^ (v * (Nat.card H : ℤ)) = a'
        rw [show v * (Nat.card H : ℤ) = 1 - u * (Nat.card G : ℤ) by omega, zpow_sub, hG,
          inv_one, mul_one, zpow_one]
      have h2 : (g, b') ^ (u * (Nat.card G : ℤ)) = (1, b') := by
        refine Prod.ext (hG g) ?_
        show b' ^ (u * (Nat.card G : ℤ)) = b'
        rw [show u * (Nat.card G : ℤ) = 1 - v * (Nat.card H : ℤ) by omega, zpow_sub, hH,
          inv_one, mul_one, zpow_one]
      have m1 := S.zpow_mem hah (v * (Nat.card H : ℤ))
      have m2 := S.zpow_mem hgb (u * (Nat.card G : ℤ))
      rw [h1] at m1
      rw [h2] at m2
      have := S.mul_mem m1 m2
      simpa using this
  · have hfst : diag.map (MonoidHom.fst C2 C2) = ⊤ := by
      rw [eq_top_iff]; intro x _; exact ⟨(x, x), rfl, rfl⟩
    have hsnd : diag.map (MonoidHom.snd C2 C2) = ⊤ := by
      rw [eq_top_iff]; intro x _; exact ⟨(x, x), rfl, rfl⟩
    have hne : diag ≠ ⊤ := by
      intro h
      have : ((Multiplicative.ofAdd (1 : ZMod 2), 1) : C2 × C2) ∈ diag := by
        rw [h]; trivial
      exact absurd (show Multiplicative.ofAdd (1 : ZMod 2) = 1 from this) (by decide)
    refine ⟨hfst, hsnd, hne, ?_⟩
    rintro ⟨A, B, h⟩
    apply hne
    have hA : A = ⊤ := by
      rw [eq_top_iff, ← hfst, h]
      rintro _ ⟨p, hp, rfl⟩; exact hp.1
    have hB : B = ⊤ := by
      rw [eq_top_iff, ← hsnd, h]
      rintro _ ⟨p, hp, rfl⟩; exact hp.2
    rw [h, hA, hB, Subgroup.top_prod_top]

/-! ### 12: the wrong step in a uniqueness argument for roots -/

abbrev C6 := Multiplicative (ZMod 6)

def h6 : C6 := Multiplicative.ofAdd 1

/-- `x.tech.bezout-on-exponents.12.solution`. -/
theorem wrong_step_for_roots :
    (∀ (G : Type*) [Group G] (g : G) (k : ℤ), IsOfFinOrder g →
      IsCoprime k (orderOf g : ℤ) → ∃ a b : ℤ, a * k + b * (orderOf g : ℤ) = 1 ∧
        (g ^ a) ^ k = g ∧
        ∀ y : G, y ^ k = g → y ^ (k * (orderOf g : ℤ)) = 1 ∧
          orderOf y ∣ k.natAbs * orderOf g ∧ (y ^ orderOf g = 1 → y = g ^ a)) ∧
    (orderOf h6 = 6 ∧ orderOf (h6 ^ 2) = 3 ∧ (h6 ^ 4) ^ 2 = h6 ^ 2 ∧
      h6 ≠ h6 ^ 4 ∧ (2 : ℤ) * 2 - 1 * 3 = 1 ∧ (h6 ^ 2) ^ 2 = h6 ^ 4 ∧ h6 ^ (2 * 3) = 1 ∧
      h6 ^ 3 ≠ 1) ∧
    (orderOf (1 : C2) = 1 ∧ (1 : C2) ^ 2 = 1 ∧ (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 ∧
      Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) ∧
    (∀ (G : Type*) [Group G] [Subsingleton G] (g : G) (k : ℤ), ∃! x : G, x ^ k = g) ∧
    (∀ (G : Type*) [Group G] [Finite G] (g : G) (k : ℤ), IsCoprime k (Nat.card G : ℤ) →
      ∃! x : G, x ^ k = g) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ g k _ hco
    obtain ⟨a, b, hab⟩ := hco
    have hn : g ^ (orderOf g : ℤ) = 1 := by rw [zpow_natCast, pow_orderOf_eq_one]
    refine ⟨a, b, hab, ?_, ?_⟩
    · rw [← zpow_mul, show a * k = 1 - (orderOf g : ℤ) * b by rw [mul_comm (orderOf g : ℤ)]; omega,
        zpow_sub, zpow_mul, hn, one_zpow, inv_one, mul_one, zpow_one]
    · intro y hy
      have hkn : y ^ (k * (orderOf g : ℤ)) = 1 := by rw [zpow_mul, hy, hn]
      refine ⟨hkn, ?_, fun hyn => ?_⟩
      · have h := orderOf_dvd_iff_zpow_eq_one.mpr hkn
        have h' := Int.natAbs_dvd_natAbs.mpr h
        simpa [Int.natAbs_mul] using h'
      · have hyn' : y ^ (orderOf g : ℤ) = 1 := by rw [zpow_natCast, hyn]
        calc y = y ^ (k * a + (orderOf g : ℤ) * b) := by
              rw [mul_comm k, mul_comm (orderOf g : ℤ), hab, zpow_one]
          _ = g ^ a := by rw [zpow_add, zpow_mul, zpow_mul, hy, hyn', one_zpow, mul_one]
  · have o6 : orderOf h6 = 6 := by
      rw [h6, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
    refine ⟨o6, ?_, by decide, by decide, by norm_num, by decide, by decide, by decide⟩
    rw [orderOf_pow' h6 (by norm_num), o6]
    rfl
  · exact ⟨orderOf_one, one_pow _, by decide, by decide⟩
  · intro G _ _ g k
    exact ⟨g, Subsingleton.elim _ _, fun y _ => Subsingleton.elim _ _⟩
  · intro G _ _ g k hco
    obtain ⟨a, b, hab⟩ := hco
    have hN : ∀ x : G, x ^ (b * (Nat.card G : ℤ)) = 1 := fun x => by
      rw [mul_comm, zpow_mul, zpow_natCast, pow_card_eq_one', one_zpow]
    have key : ∀ x : G, x ^ (a * k) = x := fun x => by
      rw [show a * k = 1 - b * (Nat.card G : ℤ) by omega, zpow_sub, hN, inv_one, mul_one, zpow_one]
    refine ⟨g ^ a, ?_, fun y hy => ?_⟩
    · show (g ^ a) ^ k = g
      rw [← zpow_mul, key]
    · rw [← hy, ← zpow_mul, mul_comm, key]

/-! ### 13: a normal subgroup of order coprime to its index -/

/-- `x.tech.bezout-on-exponents.13.solution`. -/
theorem coprime_normal_subgroup_fixed {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hco : Nat.Coprime (Nat.card N) N.index) :
    (∀ g : G, g ∈ N ↔ g ^ Nat.card N = 1) ∧ ∀ α : G ≃* G, N.map α.toMonoidHom = N := by
  have hchar : ∀ g : G, g ∈ N ↔ g ^ Nat.card N = 1 := by
    intro g
    constructor
    · intro hg
      have h : (⟨g, hg⟩ : N) ^ Nat.card N = 1 := pow_card_eq_one'
      have h' := congrArg Subtype.val h
      rwa [SubmonoidClass.coe_pow] at h'
    · intro hg
      have hm : g ^ N.index ∈ N := N.pow_index_mem g
      obtain ⟨u, v, huv⟩ := Nat.Coprime.isCoprime hco
      have h : g = (g ^ N.index) ^ v := by
        conv_lhs => rw [← zpow_one g, ← huv, zpow_add, mul_comm u, zpow_mul, zpow_natCast, hg,
          one_zpow, one_mul, mul_comm v, zpow_mul, zpow_natCast]
      rw [h]
      exact N.zpow_mem hm v
  refine ⟨hchar, fun α => ?_⟩
  apply Subgroup.eq_of_le_of_card_ge
  · rintro _ ⟨g, hg, rfl⟩
    rw [hchar]
    show (α g) ^ Nat.card N = 1
    rw [← map_pow, (hchar g).mp hg, map_one]
  · rw [Subgroup.card_map_of_injective (f := α.toMonoidHom) α.injective]

/-! ### 14: a normal complement from a power map -/

/-- `x.tech.bezout-on-exponents.14.solution`. -/
theorem normal_complement_from_power_map :
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Sylow p G),
      (∀ a ∈ (P : Subgroup G), ∀ b ∈ (P : Subgroup G), a * b = b * a) →
      ∀ V : G →* (P : Subgroup G),
      (∀ x : (P : Subgroup G), (V (x : G) : G) = (x : G) ^ (P : Subgroup G).index) →
        Nat.Coprime (P : Subgroup G).index (Nat.card (P : Subgroup G)) ∧
        (∀ x ∈ (P : Subgroup G), V x = 1 → x = 1) ∧
        Function.Surjective V ∧
        Nat.card V.ker = (P : Subgroup G).index ∧
        V.ker.Normal ∧ V.ker ⊓ (P : Subgroup G) = ⊥ ∧
        ∀ g : G, ∃ k ∈ V.ker, ∃ x ∈ (P : Subgroup G), k * x = g) ∧
    (∃ V : Perm (Fin 3) → Perm (Fin 3),
      (∀ x, V x ∈ Subgroup.zpowers (swap (0 : Fin 3) 1)) ∧
      (∀ x ∈ Subgroup.zpowers (swap (0 : Fin 3) 1), V x = x ^ 3) ∧
      ¬ ∀ g h, V (g * h) = V g * V h) ∧
    (orderOf (swap (0 : Fin 3) 1) = 2 ∧ ¬ orderOf (swap (0 : Fin 3) 1) ∣ 3 ∧
      Nat.card (Perm (Fin 3)) = 2 * 3) := by
  have ho : orderOf (swap (0 : Fin 3) 1) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  refine ⟨?_, ?_, ho, by rw [ho]; decide, by rw [Nat.card_perm, Nat.card_fin]; rfl⟩
  · intro G _ _ p hp P _ V hV
    have hco : Nat.Coprime (P : Subgroup G).index (Nat.card (P : Subgroup G)) := by
      obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp P.isPGroup
      rw [hn]
      exact Nat.Coprime.pow_right n
        ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr P.not_dvd_index)))
    have hinj : ∀ x ∈ (P : Subgroup G), V x = 1 → x = 1 := by
      intro x hx h1
      have hr : x ^ (P : Subgroup G).index = 1 := by
        have h := hV ⟨x, hx⟩
        rw [show V ((⟨x, hx⟩ : (P : Subgroup G)) : G) = 1 from h1] at h
        simpa using h.symm
      have hP : x ^ Nat.card (P : Subgroup G) = 1 := by
        have h : (⟨x, hx⟩ : (P : Subgroup G)) ^ Nat.card (P : Subgroup G) = 1 := pow_card_eq_one'
        have h' := congrArg Subtype.val h
        rwa [SubmonoidClass.coe_pow] at h'
      have h := pow_gcd_eq_one.mpr ⟨hr, hP⟩
      rwa [hco.gcd_eq_one, pow_one] at h
    let f : ↥(P : Subgroup G) → ↥(P : Subgroup G) := fun x => V (x : G)
    have hfinj : Function.Injective f := by
      intro a b hab
      have h1 : V ((a : G) * (b : G)⁻¹) = 1 := by
        rw [map_mul, map_inv, show V (a : G) = V (b : G) from hab, mul_inv_cancel]
      have h2 := hinj _ (mul_mem a.2 (inv_mem b.2)) h1
      exact Subtype.ext (mul_inv_eq_one.mp h2)
    have hsur : Function.Surjective V := fun y => by
      obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hfinj y
      exact ⟨x, hx⟩
    have hcard : Nat.card V.ker = (P : Subgroup G).index := by
      have h1 := Subgroup.card_mul_index V.ker
      rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hsur, Subgroup.card_top] at h1
      have h2 := Subgroup.card_mul_index (P : Subgroup G)
      rw [← h2, mul_comm (Nat.card (P : Subgroup G))] at h1
      exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
    have hbot : V.ker ⊓ (P : Subgroup G) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hk, hx⟩
      exact Subgroup.mem_bot.mpr (hinj x hx hk)
    refine ⟨hco, hinj, hsur, hcard, inferInstance, hbot, fun g => ?_⟩
    obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hfinj (V g)
    refine ⟨g * (x : G)⁻¹, ?_, x, x.2, inv_mul_cancel_right _ _⟩
    rw [MonoidHom.mem_ker, map_mul, map_inv, show V (x : G) = V g from hx, mul_inv_cancel]
  · have hmem : ∀ x : Perm (Fin 3), x ∈ Subgroup.zpowers (swap (0 : Fin 3) 1) ↔
        x = 1 ∨ x = swap 0 1 := by
      intro x
      constructor
      · rintro ⟨n, rfl⟩
        have h2 : (swap (0 : Fin 3) 1) ^ (2 : ℤ) = 1 := by decide
        rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left
          show swap (0 : Fin 3) 1 ^ (m + m) = 1
          rw [← two_mul, zpow_mul, h2, one_zpow]
        · right
          show swap (0 : Fin 3) 1 ^ (2 * m + 1) = swap 0 1
          rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact one_mem _
        · exact Subgroup.mem_zpowers _
    refine ⟨fun x => if x = swap 0 1 then swap 0 1 else 1, ?_, ?_, ?_⟩
    · intro x
      rw [hmem]
      dsimp only
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro x hx
      rcases (hmem x).mp hx with rfl | rfl <;> decide
    · intro h
      exact absurd (h (swap 0 1) (swap 0 2)) (by decide)

/-! ### 15: when is cubing a bijection of the units modulo n -/

lemma pow_bijective_iff (A : Type*) [CommGroup A] [Finite A] (k : ℕ) :
    Function.Bijective (fun x : A => x ^ k) ↔ Nat.Coprime k (Nat.card A) := by
  constructor
  · intro h
    rw [Nat.coprime_comm]
    apply Nat.coprime_of_dvd
    intro q hq hqA hqk
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' q hqA
    have h1 : x ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp (hx ▸ hqk)
    have h2 : x = 1 := h.1 (by simp only [h1, one_pow])
    rw [h2, orderOf_one] at hx
    exact hq.one_lt.ne hx
  · intro h
    exact (powCoprime (G := A) (Nat.coprime_comm.mp h)).bijective

lemma three_dvd_totient (n : ℕ) (hn : n ≠ 0) :
    ¬ 3 ∣ n.totient ↔ ¬ 9 ∣ n ∧ ∀ p, p.Prime → p ∣ n → p % 3 ≠ 1 := by
  have h3 : Nat.Prime 3 := Nat.prime_three
  have key : 3 ∣ n.totient ↔ 9 ∣ n ∨ ∃ p, p.Prime ∧ p ∣ n ∧ p % 3 = 1 := by
    have h9 : 9 ∣ n ↔ 2 ≤ n.factorization 3 := by
      rw [show (9 : ℕ) = 3 ^ 2 from rfl]
      exact h3.pow_dvd_iff_le_factorization hn
    rw [Nat.totient_eq_prod_factorization hn, Finsupp.prod,
      h3.prime.dvd_finsetProd_iff, Nat.support_factorization]
    constructor
    · rintro ⟨p, hp, hd⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      rcases h3.dvd_mul.mp hd with hd | hd
      · have h3p : 3 = p := (Nat.prime_dvd_prime_iff_eq h3 hpp).mp (h3.dvd_of_dvd_pow hd)
        subst h3p
        have : n.factorization 3 - 1 ≠ 0 := by
          intro h0; rw [h0] at hd; norm_num at hd
        exact Or.inl (h9.mpr (by omega))
      · have := hpp.two_le
        exact Or.inr ⟨p, hpp, Nat.dvd_of_mem_primeFactors hp, by omega⟩
    · rintro (h | ⟨p, hp, hpn, h1⟩)
      · have h2 := h9.mp h
        refine ⟨3, ?_, ?_⟩
        · exact Nat.mem_primeFactors.mpr ⟨h3, (dvd_trans (by norm_num) h), hn⟩
        · exact dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      · have := hp.two_le
        exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩, dvd_mul_of_dvd_right (by omega) _⟩
  rw [key, not_or]
  simp only [not_exists, not_and]

lemma cube_iff (n : ℕ) [NeZero n] :
    Function.Bijective (fun x : (ZMod n)ˣ => x ^ 3) ↔ ¬ 3 ∣ n.totient := by
  rw [pow_bijective_iff, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.Prime.coprime_iff_not_dvd Nat.prime_three]

/-- `x.tech.bezout-on-exponents.15.solution`. -/
theorem cube_map_on_units :
    (∀ n : ℕ, 1 ≤ n → n ≤ 30 →
      (Function.Bijective (fun x : (ZMod n)ˣ => x ^ 3) ↔
        n ∈ ([1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 15, 16, 17, 20, 22, 23, 24, 25, 29, 30] :
          List ℕ))) ∧
    (([7, 9, 13, 14, 18, 19, 21, 26, 27, 28] : List ℕ).map Nat.totient =
      [6, 6, 12, 6, 6, 18, 12, 12, 18, 12]) ∧
    (∀ n : ℕ, 1 ≤ n →
      (Function.Bijective (fun x : (ZMod n)ˣ => x ^ 3) ↔ ¬ 3 ∣ n.totient) ∧
      (¬ 3 ∣ n.totient ↔ ¬ 9 ∣ n ∧ ∀ p, p.Prime → p ∣ n → p % 3 ≠ 1) ∧
      (Function.Bijective (fun x : (ZMod n)ˣ => x ^ 2) ↔ n = 1 ∨ n = 2)) ∧
    (∀ (A : Type*) [CommGroup A] [Finite A] (k : ℕ),
      Function.Bijective (fun x : A => x ^ k) ↔ Nat.Coprime k (Nat.card A)) := by
  refine ⟨?_, by decide, ?_, fun A _ _ k => pow_bijective_iff A k⟩
  · intro n h1 h30
    have : NeZero n := ⟨by omega⟩
    rw [cube_iff]
    have key : ∀ m < 31, 1 ≤ m → (¬ 3 ∣ m.totient ↔
        m ∈ ([1, 2, 3, 4, 5, 6, 8, 10, 11, 12, 15, 16, 17, 20, 22, 23, 24, 25, 29, 30] :
          List ℕ)) := by decide
    exact key n (by omega) h1
  · intro n hn
    have : NeZero n := ⟨by omega⟩
    refine ⟨cube_iff n, three_dvd_totient n (by omega), ?_⟩
    rw [pow_bijective_iff, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.coprime_two_left]
    constructor
    · intro h
      by_contra hc
      have := Nat.totient_even (n := n) (by omega)
      exact (Nat.not_odd_iff_even.mpr this) h
    · rintro (rfl | rfl) <;> decide

end Arche.Lessons.Sol.L8.B49
