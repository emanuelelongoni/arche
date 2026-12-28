import Arche.Lessons.Sol.L6.B30Aux4
import Arche.Lessons.Nilpotent.SharpClassBound
import Arche.Lessons.Astra.NilpotentNormaliserCondition1.Powers

/-! Worked solutions on the normaliser condition and on finite `p`-groups. -/

namespace Arche.Lessons.Sol.L6.B30

open Subgroup Group
open scoped commutatorElement

-- One declaration at a time: the kernel evaluations here are too large to run side by side.
set_option Elab.async false

/-! ### Normaliser condition 15 and 17 -/

/-- `x.grp.nilpotent.normaliser-condition.15.solution` -/
theorem sylow_normal_of_maximal_normal (G : Type*) [Group G] [Finite G]
    (h : ∀ M : Subgroup G, IsCoatom M → M.Normal) (p : ℕ) [Fact p.Prime] (P : Sylow p G) :
    (P : Subgroup G).Normal := by
  by_contra hP
  have hne : normalizer ((P : Subgroup G) : Set G) ≠ ⊤ := fun e => hP (normalizer_eq_top_iff.1 e)
  obtain ⟨M, hM, hle⟩ := (eq_top_or_exists_le_coatom _).resolve_left hne
  have := h M hM
  have hPM : (P : Subgroup G) ≤ M := le_normalizer.trans hle
  have fr := Sylow.normalizer_sup_eq_top' P hPM
  exact hM.1 (top_le_iff.1 (fr ▸ sup_le hle le_rfl))

/-- `x.grp.nilpotent.normaliser-condition.17.solution` -/
theorem finite_index_in_nilpotent.{u} :
    (∀ (G : Type u) [Group G] [IsNilpotent G] (H : Subgroup G) [H.FiniteIndex],
      (H.normalCore.Normal ∧ H.normalCore ≤ H ∧ H.normalCore.FiniteIndex ∧
        H.normalCore.index ≤ H.index.factorial ∧
        Monoid.exponent (G ⧸ H.normalCore) ∣ H.index) ∧
      (∀ q : ℕ, q.Prime → q ∣ H.normalCore.index → q ∣ H.index) ∧
      (∀ p a : ℕ, p.Prime → H.index = p ^ a → ∃ b, H.normalCore.index = p ^ b)) ∧
    (let H : Subgroup (Equiv.Perm (Fin 3)) := zpowers (Equiv.swap 0 1);
      H.index = 3 ∧ H.normalCore = ⊥ ∧
      ∀ K : Subgroup (Equiv.Perm (Fin 3)), K.Normal → K ≤ H →
        K = ⊥ ∧ K.index = 6 ∧ 2 ∣ K.index ∧ ¬ 2 ∣ H.index) := by
  constructor
  · intro G _ _ H _
    have pw : ∀ x : G, x ^ H.index ∈ H := fun x =>
      Astra.NilpotentNormaliserCondition1.Powers.certificate.{u,u,u}.2.1 G H x
    have hexp : ∀ y : G ⧸ H.normalCore, y ^ H.index = 1 := by
      intro y
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      intro g
      have := pw (g * x * g⁻¹)
      rwa [conj_pow] at this
    have hq : ∀ q : ℕ, q.Prime → q ∣ H.normalCore.index → q ∣ H.index := by
      intro q hq hd
      haveI := Fact.mk hq
      obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ H.normalCore) q hd
      rw [← hy]; exact orderOf_dvd_of_pow_eq_one (hexp y)
    refine ⟨⟨inferInstance, H.normalCore_le, inferInstance, ?_,
      Monoid.exponent_dvd_of_forall_pow_eq_one hexp⟩, hq, ?_⟩
    · exact Nat.le_of_dvd (Nat.factorial_pos _)
        (Astra.NilpotentNormaliserCondition1.Powers.certificate.{u,u,u}.2.2.2 G H).1
    · intro p a hp ha
      refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd FiniteIndex.index_ne_zero fun {d} hd hdv => ?_⟩
      have := hq d hd hdv
      rw [ha] at this
      exact (Nat.prime_dvd_prime_iff_eq hd hp).1 (hd.dvd_of_dvd_pow this)
  · intro H
    have hH : Nat.card H = 2 := by
      rw [Nat.card_zpowers]
      exact orderOf_eq_prime (by decide) (by decide)
    have h6 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_perm, Nat.card_fin]; rfl
    have hi : H.index = 3 := by
      have := H.card_mul_index
      rw [hH, h6] at this; omega
    have key : ∀ K : Subgroup (Equiv.Perm (Fin 3)), K.Normal → K ≤ H → K = ⊥ := by
      intro K hK hle
      rw [eq_bot_iff]
      intro k hk
      have h1 := hle hk
      have h2 := hle (hK.conj_mem k hk (Equiv.swap 1 2))
      have mem : ∀ z ∈ H, z = 1 ∨ z = Equiv.swap 0 1 := by
        intro z hz
        have hf : IsOfFinOrder (Equiv.swap (0 : Fin 3) 1) := isOfFinOrder_of_finite _
        obtain ⟨m, rfl⟩ := hf.mem_powers_iff_mem_zpowers.2 hz
        have o : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 := orderOf_eq_prime (by decide) (by decide)
        have := pow_mod_orderOf (Equiv.swap (0 : Fin 3) 1) m
        rw [o] at this
        change Equiv.swap (0 : Fin 3) 1 ^ m = 1 ∨ Equiv.swap (0 : Fin 3) 1 ^ m = _
        rw [← this]
        rcases Nat.mod_two_eq_zero_or_one m with e | e <;> simp [e]
      rcases mem k h1 with e | e
      · exact e
      · subst e
        rcases mem _ h2 with e | e
        · exact absurd e (by decide)
        · exact absurd e (by decide)
    refine ⟨hi, key _ inferInstance H.normalCore_le, fun K hK hle => ?_⟩
    have e := key K hK hle
    have : K.index = 6 := by rw [e, index_bot, h6]
    exact ⟨e, this, by omega, by omega⟩

open DihedralGroup in
/-- `x.grp.nilpotent.normaliser-condition.14.solution` -/
theorem dihedral_tower (k : ℕ) (hk : 1 ≤ k) :
    let H : Subgroup (DihedralGroup (2 ^ k)) := zpowers (sr 0)
    Nat.card {C : Subgroup (DihedralGroup (2 ^ k)) // ∃ g, C = H.map (MulAut.conj g).toMonoidHom}
        = 2 ^ (k - 1) ∧
    (∀ j ≤ k, tower H j = closure {sr 0, r ((2 ^ (k - j) : ℕ) : ZMod (2 ^ k))} ∧
      Nat.card (tower H j) = 2 ^ (j + 1)) ∧
    (∀ m < k, ncl H (closure {sr 0, r ((2 ^ m : ℕ) : ZMod (2 ^ k))}) =
      closure {sr 0, r ((2 ^ (m + 1) : ℕ) : ZMod (2 ^ k))}) ∧
    HasDefect H k ∧
    (∀ c : ℕ, 1 ≤ c → IsNilpotent (DihedralGroup (2 ^ c)) ∧
      nilpotencyClass (DihedralGroup (2 ^ c)) = c ∧
      HasDefect (zpowers (sr (0 : ZMod (2 ^ c)))) c) := by
  intro H
  have t := Dih.tower_eq k
  refine ⟨Dih.conj_card k hk, fun j hj => ?_, fun m hm => ?_, ?_, fun c hc => ?_⟩
  · rw [t j hj, ← Dih.K_eq, Dih.card_K k (by omega)]
    exact ⟨rfl, by congr 1; omega⟩
  · rw [← Dih.K_eq, ← Dih.K_eq]; exact Dih.ncl_K k hm
  · exact Dih.defect k
  · have := (Astra.NilpotentNormaliserCondition1.Chains.upper
      (⊥ : Subgroup PUnit.{1})).2.2.2.2.2.1 c hc
    exact ⟨this.1, this.2.1, Dih.defect c⟩

open DihedralGroup in
/-- `x.grp.nilpotent.p-groups-nilpotent.04.solution` -/
theorem dihedral_not_nilpotent (n : ℕ) (hn : 0 < n) (h2 : ¬ ∃ a, n = 2 ^ a) :
    ∃ a b : ℕ, n = 2 ^ a * b ∧ Odd b ∧ 3 ≤ b ∧
      orderOf (r ((2 ^ a : ℕ) : ZMod n)) = b ∧
      Nonempty (closure {r ((2 ^ a : ℕ) : ZMod n), sr 0} ≃* DihedralGroup b) ∧
      center (DihedralGroup b) = ⊥ ∧ ¬ IsNilpotent (DihedralGroup b) ∧
      ¬ IsNilpotent (DihedralGroup n) ∧
      Nat.card (closure {r (b : ZMod n), sr 0}) = 2 ^ (a + 1) ∧
      (∃ P : Sylow 2 (DihedralGroup n), (P : Subgroup (DihedralGroup n)) =
        closure {r (b : ZMod n), sr 0}) ∧
      ¬ (closure {r (b : ZMod n), sr 0}).Normal := by
  obtain ⟨a, b, hb, hab⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hb3 : 3 ≤ b := by
    rcases hb with ⟨t, ht⟩
    rcases t with _ | t
    · exact absurd ⟨a, by rw [hab, ht]; simp⟩ h2
    · omega
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero b := ⟨by omega⟩
  have e1 := emb_range (2 ^ a) b n hab.symm
  have inj := emb_inj (2 ^ a) b n hab.symm (by positivity)
  have hcen : center (DihedralGroup b) = ⊥ :=
    DihedralGroup.center_eq_bot_of_odd_ne_one hb (by omega)
  have : Nontrivial (DihedralGroup b) := ⟨⟨sr 0, 1, fun h => by cases h⟩⟩
  have nnb : ¬ IsNilpotent (DihedralGroup b) := fun h =>
    Group.IsNilpotent.center_ne_bot (G := DihedralGroup b) hcen
  have iso : DihedralGroup b ≃* closure {r ((2 ^ a : ℕ) : ZMod n), sr 0} :=
    (MonoidHom.ofInjective inj).trans (MulEquiv.subgroupCongr e1)
  have hP : Nat.card (closure {r (b : ZMod n), sr 0}) = 2 ^ (a + 1) := by
    have hm : b * 2 ^ a = n := by rw [hab, mul_comm]
    rw [← emb_range b (2 ^ a) n hm, ← Nat.card_congr
      (MonoidHom.ofInjective (emb_inj b (2 ^ a) n hm (by omega))).toEquiv,
      DihedralGroup.nat_card, pow_succ']
  refine ⟨a, b, hab, hb, hb3, ?_, ⟨iso.symm⟩, hcen, nnb, ?_, hP, ?_, ?_⟩
  · rw [orderOf_r, ZMod.val_natCast]
    have : 2 ^ a < n := by
      rw [hab]; exact lt_mul_of_one_lt_right (by positivity) (by omega)
    rw [Nat.mod_eq_of_lt this, Nat.gcd_eq_right ⟨b, hab⟩, hab, Nat.mul_div_cancel_left _ (by positivity)]
  · intro h
    have := h
    exact nnb (isNilpotent_of_ker_le_center (emb (2 ^ a) b n hab.symm)
      (((MonoidHom.ker_eq_bot_iff _).2 inj).le.trans bot_le))
  · have hp := IsPGroup.of_card (p := 2) hP
    have hi : ¬ 2 ∣ (closure {r (b : ZMod n), sr 0}).index := by
      have hc := (closure {r (b : ZMod n), sr 0}).card_mul_index
      rw [hP, DihedralGroup.nat_card] at hc
      have : (closure {r (b : ZMod n), sr 0}).index = b := by
        have e : 2 ^ (a + 1) * (closure {r (b : ZMod n), sr 0}).index = 2 ^ (a + 1) * b := by
          exact hc.trans ((congrArg (2 * ·) hab).trans (by ring))
        exact mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) e
      rw [this]; exact hb.not_two_dvd_nat
    exact ⟨hp.toSylow hi, rfl⟩
  · intro hN
    have hm : b * 2 ^ a = n := by rw [hab, mul_comm]
    have h1 : sr (0 : ZMod n) ∈ closure {r (b : ZMod n), sr 0} := subset_closure (by simp)
    have h3 := hN.conj_mem _ h1 (r 1)
    have e : r 1 * sr 0 * (r (1 : ZMod n))⁻¹ = sr (-2) := by
      simp; ring
    rw [e, ← emb_range b (2 ^ a) n hm] at h3
    obtain ⟨(i | i), hi⟩ := h3 <;> obtain ⟨z, rfl⟩ := ZMod.intCast_surjective i
    · rw [(emb_spec b (2 ^ a) n hm z).1] at hi; exact absurd hi (by simp)
    · rw [(emb_spec b (2 ^ a) n hm z).2] at hi
      have h4 : (((b : ℤ) * z : ℤ) : ZMod n) = ((-2 : ℤ) : ZMod n) := by
        push_cast; exact sr.inj hi
      rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h4
      have h5 : (b : ℤ) ∣ -2 - b * z :=
        (Int.natCast_dvd_natCast.2 ⟨2 ^ a, hm.symm⟩).trans h4
      have h6 : (b : ℤ) ∣ -2 := by
        have := dvd_add h5 (dvd_mul_right (b : ℤ) z)
        rwa [sub_add_cancel] at this
      have h7 : b ∣ 2 := by
        rw [dvd_neg] at h6; exact_mod_cast h6
      have := Nat.le_of_dvd (by omega) h7
      omega

/-- `x.grp.nilpotent.p-groups-nilpotent.02.solution` -/
theorem order_sixteen :
    -- 1. `M₁₆`
    ((Function.Injective (affine chiM) ∧
        (∀ σ, σ ∈ (affine chiM).range ↔
          ∃ u ∈ ({1, 5} : Set (ZMod 8)), ∃ b, ∀ t, σ t = u * t + b) ∧
        Nat.card (Tw chiM) = 16) ∧
      (let r : Tw chiM := ⟨1, 0⟩; let s : Tw chiM := ⟨0, 1⟩;
        s⁻¹ * r * s = r ^ 5 ∧ center (Tw chiM) = zpowers (r ^ 2) ∧
        _root_.commutator (Tw chiM) = zpowers (r ^ 4) ∧
        Nat.card (center (Tw chiM)) = 4 ∧ Nat.card (_root_.commutator (Tw chiM)) = 2 ∧
        IsNilpotent (Tw chiM) ∧ nilpotencyClass (Tw chiM) = 2)) ∧
    -- 2. `C₄ ⋊ C₄`
    (let a : Tw chiC := ⟨1, 0⟩; let b : Tw chiC := ⟨0, 1⟩;
      a ^ 4 = 1 ∧ b ^ 4 = 1 ∧ b⁻¹ * a * b = a⁻¹ ∧ closure {a, b} = ⊤ ∧ Nat.card (Tw chiC) = 16 ∧
      (∀ (G : Type*) [Group G] (x y : G), x ^ 4 = 1 → y ^ 4 = 1 → y⁻¹ * x * y = x⁻¹ →
        ∃ f : Tw chiC →* G, f a = x ∧ f b = y) ∧
      center (Tw chiC) = closure {a ^ 2, b ^ 2} ∧ _root_.commutator (Tw chiC) = zpowers (a ^ 2) ∧
      Nat.card (center (Tw chiC)) = 4 ∧ Nat.card (_root_.commutator (Tw chiC)) = 2 ∧
      IsNilpotent (Tw chiC) ∧ nilpotencyClass (Tw chiC) = 2) ∧
    -- 3. `Q₈ × C₂`
    (let G := QuaternionGroup 2 × Multiplicative (ZMod 2);
      Nat.card G = 16 ∧ center G = (zpowers (.a 2 : QuaternionGroup 2)).prod ⊤ ∧
      _root_.commutator G = (zpowers (.a 2 : QuaternionGroup 2)).prod ⊥ ∧
      Nat.card (center G) = 4 ∧ Nat.card (_root_.commutator G) = 2 ∧
      IsNilpotent G ∧ nilpotencyClass G = 2) ∧
    -- 4. `SD₁₆`
    ((Function.Injective (affine chiS) ∧
        (∀ σ, σ ∈ (affine chiS).range ↔
          ∃ u ∈ ({1, 3} : Set (ZMod 8)), ∃ b, ∀ t, σ t = u * t + b) ∧
        Nat.card (Tw chiS) = 16) ∧
      (let r : Tw chiS := ⟨1, 0⟩; let s : Tw chiS := ⟨0, 1⟩;
        s⁻¹ * r * s = r ^ 3 ∧ center (Tw chiS) = zpowers (r ^ 4) ∧
        _root_.commutator (Tw chiS) = zpowers (r ^ 2) ∧
        Nat.card (center (Tw chiS)) = 2 ∧ Nat.card (_root_.commutator (Tw chiS)) = 4 ∧
        IsNilpotent (Tw chiS) ∧ nilpotencyClass (Tw chiS) = 3)) ∧
    -- 5. `Q₁₆`
    (let r : QuaternionGroup 4 := .a 1; let s : QuaternionGroup 4 := .xa 0;
      r ^ 8 = 1 ∧ s ^ 2 = r ^ 4 ∧ s⁻¹ * r * s = r⁻¹ ∧ closure {r, s} = ⊤ ∧
      Nat.card (QuaternionGroup 4) = 16 ∧
      (∀ (G : Type*) [Group G] (x y : G), x ^ 8 = 1 → y ^ 2 = x ^ 4 → y⁻¹ * x * y = x⁻¹ →
        ∃ f : QuaternionGroup 4 →* G, f r = x ∧ f s = y) ∧
      center (QuaternionGroup 4) = zpowers (r ^ 4) ∧
      _root_.commutator (QuaternionGroup 4) = zpowers (r ^ 2) ∧
      Nat.card (center (QuaternionGroup 4)) = 2 ∧
      Nat.card (_root_.commutator (QuaternionGroup 4)) = 4 ∧
      IsNilpotent (QuaternionGroup 4) ∧ nilpotencyClass (QuaternionGroup 4) = 3) ∧
    -- 6. the matrix group
    (∃ F : Pa →* (Matrix (Fin 2) (Fin 2) ℂ)ˣ, Function.Injective F ∧
      (∃ X Z J : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, (X : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] ∧
        (Z : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] ∧
        (J : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • 1 ∧ F.range = Subgroup.closure {X, Z, J}) ∧
      Nat.card Pa = 16 ∧ center Pa = zpowers (⟨1, 0, 0⟩ : Pa) ∧
      (F ⟨1, 0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • 1 ∧
      _root_.commutator Pa = zpowers (⟨2, 0, 0⟩ : Pa) ∧
      (F ⟨2, 0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) = -1 ∧
      Nat.card (center Pa) = 4 ∧ Nat.card (_root_.commutator Pa) = 2 ∧
      IsNilpotent Pa ∧ nilpotencyClass Pa = 2) := by
  have range : ∀ (χ : AddChar (ZMod 2) (ZMod 8)) (u : ZMod 8), χ 1 = u → ∀ σ,
      σ ∈ (affine χ).range ↔ ∃ v ∈ ({1, u} : Set (ZMod 8)), ∃ b, ∀ t, σ t = v * t + b := by
    intro χ u hu σ
    have two : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
    constructor
    · rintro ⟨g, rfl⟩
      refine ⟨χ g.y, ?_, g.x, fun t => rfl⟩
      rcases two g.y with e | e <;> simp [e, hu]
    · rintro ⟨v, hv, b, h⟩
      obtain ⟨y, hy⟩ : ∃ y, χ y = v := by
        rcases hv with rfl | rfl
        · exact ⟨0, χ.map_zero_eq_one⟩
        · exact ⟨1, hu⟩
      refine ⟨⟨b, y⟩, Equiv.ext fun t => ?_⟩
      change χ y * t + b = σ t
      rw [h, hy]
  have c16 (χ : AddChar (ZMod 2) (ZMod 8)) : Nat.card (Tw χ) = 16 := by rw [Tw.card]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨affine_inj _ (by decide), range _ _ (by decide), c16 _⟩, ?_⟩
    intro r s
    have z : center (Tw chiM) = zpowers (r ^ 2) := center_eq _ (by decide +kernel) 4 (by decide +kernel)
    have d : _root_.commutator (Tw chiM) = zpowers (r ^ 4) :=
      derived_eq _ r s (by decide +kernel) 2 (by decide +kernel)
    exact ⟨by decide +kernel, z, d, by rw [z]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      by rw [d]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      two_of _ (by rw [z]; exact ⟨2, by decide +kernel⟩) (by decide +kernel) d⟩
  · intro a b
    have gen : closure {a, b} = ⊤ := by
      rw [eq_top_iff]; intro g _
      have : ∀ g : Tw chiC, ∃ i j : Fin 4, g = (⟨1, 0⟩ : Tw chiC) ^ (i : ℕ) * (⟨0, 1⟩ : Tw chiC) ^ (j : ℕ) := by
        decide +kernel
      obtain ⟨i, j, e⟩ := this g
      rw [e]
      exact mul_mem (pow_mem (subset_closure (by simp [a])) _) (pow_mem (subset_closure (by simp [b])) _)
    have zc : center (Tw chiC) = closure {a ^ 2, b ^ 2} := by
      apply le_antisymm
      · intro z hz
        have : ∀ z : Tw chiC, (∀ g, g * z = z * g) → ∃ i j : Fin 2,
            z = ((⟨1, 0⟩ : Tw chiC) ^ 2) ^ (i : ℕ) * ((⟨0, 1⟩ : Tw chiC) ^ 2) ^ (j : ℕ) := by
          decide +kernel
        obtain ⟨i, j, e⟩ := this z (mem_center_iff.1 hz)
        rw [e]
        exact mul_mem (pow_mem (subset_closure (by simp [a])) _) (pow_mem (subset_closure (by simp [b])) _)
      · rw [closure_le]
        have h1 : ∀ g : Tw chiC, g * (⟨1, 0⟩ : Tw chiC) ^ 2 = (⟨1, 0⟩ : Tw chiC) ^ 2 * g := by decide +kernel
        have h2 : ∀ g : Tw chiC, g * (⟨0, 1⟩ : Tw chiC) ^ 2 = (⟨0, 1⟩ : Tw chiC) ^ 2 * g := by decide +kernel
        rintro x (rfl | rfl)
        · exact mem_center_iff.2 h1
        · exact mem_center_iff.2 h2
    have d : _root_.commutator (Tw chiC) = zpowers (a ^ 2) :=
      derived_eq _ b a (by decide +kernel) 2 (by decide +kernel)
    have cz : Nat.card (center (Tw chiC)) = 4 := by
      rw [Nat.card_eq_fintype_card]
      rw [Fintype.card_of_subtype (Finset.univ.filter fun z : Tw chiC => ∀ g, g * z = z * g)
        (fun z => by simp [mem_center_iff])]
      decide +kernel
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, gen, by rw [Tw.card],
      fun G _ x y hx hy h => c4_universal G x y hx hy h, zc, d, cz,
      by rw [d]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      two_of _ (by rw [zc]; exact subset_closure (by simp)) (by decide +kernel) d⟩
  · intro G
    have z : center G = (zpowers (.a 2 : QuaternionGroup 2)).prod ⊤ := by
      rw [Subgroup.center_prod, CommGroup.center_eq_top,
        center_eq (.a 2 : QuaternionGroup 2) (by decide) 2 (by decide)]
    have d : _root_.commutator G = zpowers ((.a 2, 1) : G) :=
      derived_eq _ (.a 1, 1) (.xa 0, 1) (by decide +kernel) 2 (by decide +kernel)
    have e : zpowers ((.a 2, 1) : G) = (zpowers (.a 2 : QuaternionGroup 2)).prod ⊥ := by
      apply le_antisymm
      · rw [zpowers_le]; exact ⟨mem_zpowers _, rfl⟩
      · rintro ⟨x, y⟩ ⟨⟨k, hk⟩, hy⟩
        refine ⟨k, Prod.ext ?_ ?_⟩
        · exact hk
        · exact (Subgroup.mem_bot.1 hy).symm ▸ one_zpow k
    have o : Nat.card (zpowers (.a 2 : QuaternionGroup 2)) = 2 :=
      card_zp (by omega) (by decide) (by decide)
    refine ⟨?_, z, d.trans e, ?_, ?_, two_of _ ?_ (by decide) d⟩
    · change Nat.card (QuaternionGroup 2 × Multiplicative (ZMod 2)) = 16
      rw [Nat.card_prod, Nat.card_eq_fintype_card, QuaternionGroup.card,
        show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_zmod 2]
    · rw [z, Nat.card_congr (Subgroup.prodEquiv _ _).toEquiv, Nat.card_prod, o, card_top,
        show Nat.card (Multiplicative (ZMod 2)) = 2 from Nat.card_zmod 2]
    · rw [d]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel)
    · exact mem_center_iff.2 (by decide +kernel)
  · refine ⟨⟨affine_inj _ (by decide), range _ _ (by decide), c16 _⟩, ?_⟩
    intro r s
    have z : center (Tw chiS) = zpowers (r ^ 4) := center_eq _ (by decide +kernel) 2 (by decide +kernel)
    have d : _root_.commutator (Tw chiS) = zpowers (r ^ 2) :=
      derived_eq _ s r (by decide +kernel) 4 (by decide +kernel)
    exact ⟨by decide +kernel, z, d, by rw [z]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      by rw [d]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      three_of _ 4 d (by decide +kernel) (by omega) (by decide +kernel) s (by decide +kernel)⟩
  · intro r s
    have z : center (QuaternionGroup 4) = zpowers (r ^ 4) :=
      center_eq _ (by decide +kernel) 2 (by decide +kernel)
    have d : _root_.commutator (QuaternionGroup 4) = zpowers (r ^ 2) :=
      derived_eq _ r s (by decide +kernel) 4 (by decide +kernel)
    have gen : closure {r, s} = ⊤ := by
      rw [eq_top_iff]; intro g _
      have : ∀ g : QuaternionGroup 4, ∃ i : Fin 2, ∃ j : Fin 8,
          g = (.xa 0 : QuaternionGroup 4) ^ (i : ℕ) * (.a 1 : QuaternionGroup 4) ^ (j : ℕ) := by
        decide +kernel
      obtain ⟨i, j, e⟩ := this g
      rw [e]
      exact mul_mem (pow_mem (subset_closure (by simp [s])) _) (pow_mem (subset_closure (by simp [r])) _)
    exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, gen,
      by rw [Nat.card_eq_fintype_card, QuaternionGroup.card],
      fun G _ x y hx hy h => q16_universal G x y hx hy h, z, d,
      by rw [z]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      by rw [d]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      three_of _ 4 d (by decide +kernel) (by omega) (by decide +kernel) s (by decide +kernel)⟩
  · have z : center Pa = zpowers (⟨1, 0, 0⟩ : Pa) := center_eq _ (by decide +kernel) 4 (by decide +kernel)
    have d : _root_.commutator Pa = zpowers (⟨2, 0, 0⟩ : Pa) :=
      derived_eq _ ⟨0, 1, 0⟩ ⟨0, 0, 1⟩ (by decide +kernel) 2 (by decide +kernel)
    have vJ : (paMat.toHomUnits ⟨1, 0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) = Complex.I • 1 := by
      change Complex.I ^ (1 : ZMod 4).val • PP 0 0 = _
      simp [PP, show (1 : ZMod 4).val = 1 from rfl]
    have vm : (paMat.toHomUnits ⟨2, 0, 0⟩ : Matrix (Fin 2) (Fin 2) ℂ) = -1 := by
      change Complex.I ^ (2 : ZMod 4).val • PP 0 0 = _
      simp [PP, show (2 : ZMod 4).val = 2 from rfl]
    refine ⟨paMat.toHomUnits, fun g h e => paMat_inj (congrArg Units.val e),
      ⟨_, _, _, ?_, ?_, vJ, (range_units paMat _ pa_gen).trans (by rw [Set.image_insert_eq,
        Set.image_insert_eq, Set.image_singleton])⟩, Pa.card, z, vJ, d, vm,
      by rw [z]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      by rw [d]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel),
      two_of _ (by rw [z]; exact ⟨2, by decide +kernel⟩) (by decide +kernel) d⟩
    · change Complex.I ^ (0 : ZMod 4).val • PP 1 0 = _
      simp [PP_entries]
    · change Complex.I ^ (0 : ZMod 4).val • PP 0 1 = _
      simp [PP_entries]

/-! ### Groups of order 32 -/

/-- `x.grp.nilpotent.p-groups-nilpotent.03.solution` -/
theorem order_thirty_two :
    (∀ (G : Type*) [Group G], Nat.card G = 32 → IsNilpotent G ∧ nilpotencyClass G ≤ 4) ∧
    ¬ (∀ (G : Type) [Group G], Nat.card G = 32 → Nat.card (center G) = 2 → nilpotencyClass G = 4) ∧
    (∃ F : Ex →* (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ˣ, Function.Injective F ∧
      (∃ A B C D : (Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)ˣ,
        (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = Matrix.kroneckerMap (· * ·) !![0, 1; 1, 0] 1 ∧
        (B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = Matrix.kroneckerMap (· * ·) !![1, 0; 0, -1] 1 ∧
        (C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = Matrix.kroneckerMap (· * ·) 1 !![0, 1; 1, 0] ∧
        (D : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = Matrix.kroneckerMap (· * ·) 1 !![1, 0; 0, -1] ∧
        F.range = Subgroup.closure {A, B, C, D}) ∧
      Nat.card Ex = 32 ∧ (F ⟨1, 0, 0, 0, 0⟩ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = -1 ∧
      center Ex = zpowers (⟨1, 0, 0, 0, 0⟩ : Ex) ∧ Nat.card (center Ex) = 2 ∧
      _root_.commutator Ex = center Ex ∧ IsNilpotent Ex ∧ nilpotencyClass Ex = 2 ∧
      Nat.card (Ex ⧸ center Ex) = 2 ^ 4 ∧ ∀ g : Ex, g ^ 2 ∈ center Ex) := by
  have z : center Ex = zpowers (⟨1, 0, 0, 0, 0⟩ : Ex) :=
    center_eq _ (by decide +kernel) 2 (by decide +kernel)
  have d : _root_.commutator Ex = zpowers (⟨1, 0, 0, 0, 0⟩ : Ex) :=
    derived_eq _ ⟨0, 1, 0, 0, 0⟩ ⟨0, 0, 1, 0, 0⟩ (by decide +kernel) 2 (by decide +kernel)
  have cz : Nat.card (center Ex) = 2 := by
    rw [z]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel)
  have cl := two_of _ (by rw [z]; exact mem_zpowers _) (by decide +kernel) d
  refine ⟨fun G _ h => ?_, fun H => ?_, ?_⟩
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Arche.Lessons.Nilpotent.SharpClassBound.abelianisation_is_not_cyclic (p := 2) (n := 5)
      (by rw [h]; norm_num) (by omega)
  · have := H Ex Ex.card cz
    rw [cl.2] at this; omega
  · have vm : (exMat.toHomUnits ⟨1, 0, 0, 0, 0⟩ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = -1 := by
      change sg 1 • Matrix.kroneckerMap (· * ·) (PP 0 0) (PP 0 0) = -1
      simp [sg, PP, ZMod.val_one, Matrix.one_kronecker_one]
    refine ⟨exMat.toHomUnits, fun g h e => exMat_inj (congrArg Units.val e),
      ⟨_, _, _, _, ?_, ?_, ?_, ?_, (range_units exMat _ ex_gen).trans (by
        rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton])⟩,
      Ex.card, vm, z, cz, d.trans z.symm, cl.1, cl.2, ?_, ?_⟩
    · change sg 0 • Matrix.kroneckerMap (· * ·) (PP 1 0) (PP 0 0) = _
      simp [sg, PP, PX, ZMod.val_one]
    · change sg 0 • Matrix.kroneckerMap (· * ·) (PP 0 1) (PP 0 0) = _
      simp [sg, PP, PZ, ZMod.val_one]
    · change sg 0 • Matrix.kroneckerMap (· * ·) (PP 0 0) (PP 1 0) = _
      simp [sg, PP, PX, ZMod.val_one]
    · change sg 0 • Matrix.kroneckerMap (· * ·) (PP 0 0) (PP 0 1) = _
      simp [sg, PP, PZ, ZMod.val_one]
    · have := (center Ex).card_eq_card_quotient_mul_card_subgroup
      rw [Ex.card, cz] at this; omega
    · intro g
      have : ∀ g h : Ex, h * g ^ 2 = g ^ 2 * h := by decide +kernel
      exact mem_center_iff.2 (this g)

/-! ### The unitriangular group of order 64 -/

open U4 in
/-- `x.grp.nilpotent.normaliser-condition.16.solution` -/
theorem unitriangular_four :
    -- the model: `W` is the group of 4 × 4 upper unitriangular matrices over `𝔽₂`
    (Function.Injective toMat ∧
      (∀ M, (∃ g, toMat g = M) ↔ (∀ i, M i i = 1) ∧ ∀ i j, j < i → M i j = 0) ∧ Nat.card W = 64) ∧
    -- (a)
    (IsNilpotent W ∧ nilpotencyClass W = 3 ∧ (∀ H : Subgroup W, IsChain H 3) ∧
      center W = zpowers E14 ∧ (⊤ : Subgroup W).lowerCentralSeries 2 = zpowers E14 ∧
      upperCentralSeries W 2 = K2 ∧ (⊤ : Subgroup W).lowerCentralSeries 1 = K2 ∧
      (∀ g : W, g ∈ K2 ↔ g.a = 0 ∧ g.b = 0 ∧ g.c = 0) ∧ Nat.card (center W) = 2 ∧ Nat.card K2 = 8 ∧
      (∀ C : Subgroup W, C ≤ upperCentralSeries W 1 → IsChain C 1) ∧
      (∀ C : Subgroup W, C ≤ upperCentralSeries W 2 → IsChain C 2) ∧
      (∀ g : W, HasDefect (zpowers g) 3 → g.a ≠ 0 ∨ g.b ≠ 0 ∨ g.c ≠ 0)) ∧
    -- (b)
    (orderOf x = 4 ∧ x ^ 2 = E13 ∧ (toMat x = !![1, 1, 0, 0; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1]) ∧
      E12⁻¹ * x * E12 = x⁻¹ ∧ E23⁻¹ * x * E23 = x⁻¹ ∧
      E34⁻¹ * x * E34 = ⟨1, 1, 0, 0, 1, 0⟩ ∧
      ncl (zpowers x) ⊤ = K1 ∧ K1 = zpowers x ⊔ K2 ∧ Nat.card K1 = 16 ∧
      ncl (zpowers x) K1 = Kx ∧ Kx = closure {x, E14} ∧ Nat.card Kx = 8 ∧
      (∀ g ∈ Kx, ∀ h ∈ Kx, g * h = h * g) ∧ ncl (zpowers x) Kx = zpowers x ∧
      HasDefect (zpowers x) 3 ∧
      (∀ g : W, g⁻¹ * x * g = ⟨1, 1, 0, g.a + g.b, g.c, g.e + g.a * g.c⟩) ∧
      tower (zpowers x) 1 = P1 ∧ tower (zpowers x) 2 = M1 ∧ tower (zpowers x) 3 = ⊤ ∧
      Nat.card (zpowers x) = 4 ∧ Nat.card P1 = 16 ∧ Nat.card M1 = 32 ∧ Steps (zpowers x) 3) ∧
    -- (c)
    (orderOf w = 2 ∧ (∀ g : W, g⁻¹ * w * g = ⟨1, 0, 0, g.b, 0, g.e⟩) ∧
      (∀ α β : ZMod 2, ∃ g : W, g⁻¹ * w * g = ⟨1, 0, 0, α, 0, β⟩) ∧
      (∀ g : W, g * w = w * g ↔ g.b = 0 ∧ g.e = 0) ∧
      ncl (zpowers w) ⊤ = Row ∧ Row = closure {E12, E13, E14} ∧ Nat.card Row = 8 ∧
      (∀ g ∈ Row, ∀ h ∈ Row, g * h = h * g) ∧ HasDefect (zpowers w) 2 ∧
      tower (zpowers w) 1 = Cw ∧ tower (zpowers w) 2 = M2 ∧ tower (zpowers w) 3 = ⊤ ∧
      Nat.card (zpowers w) = 2 ∧ Nat.card Cw = 16 ∧ Nat.card M2 = 32 ∧ Steps (zpowers w) 3 ∧
      (∀ (G : Type*) [Group G] (H : Subgroup G) (j : ℕ), tower H j = ⊤ → IsChain H j)) ∧
    -- (d)
    (Nat.card {C : Subgroup W // IsCyclic C} = 46 ∧
      Nat.card {C : Subgroup W // IsCyclic C ∧ C = ⊥ ∧ HasDefect C 1 ∧ Steps C 1} = 1 ∧
      Nat.card {C : Subgroup W // IsCyclic C ∧ C = zpowers E14 ∧ Nat.card C = 2 ∧
        HasDefect C 1 ∧ Steps C 1} = 1 ∧
      (∀ row ∈ [(2, 2, 2, 14), (2, 2, 3, 12), (4, 2, 2, 6), (4, 3, 3, 12)],
        Nat.card {C : Subgroup W // IsCyclic C ∧ Nat.card C = row.1 ∧ ¬ C ≤ center W ∧
          HasDefect C row.2.1 ∧ Steps C row.2.2.1} = row.2.2.2) ∧
      (∀ g : W, HasDefect (zpowers g) 3 ↔ g.b = 1 ∧ (g.a = 1 ∨ g.c = 1)) ∧
      (∀ g : W, HasDefect (zpowers g) 3 → orderOf g = 4) ∧
      (∀ g : W, (∃ d s, HasDefect (zpowers g) d ∧ Steps (zpowers g) s ∧ d < s) ↔
        orderOf g = 2 ∧ g.b = 0 ∧ (g.a = 1 ∨ g.c = 1) ∧ g ≠ E14)) := by
  have cz : Nat.card (center W) = 2 := by
    rw [center_eq_E14]; exact card_zp (by omega) (by decide +kernel) (by decide +kernel)
  have l1 : (⊤ : Subgroup W).lowerCentralSeries 1 = K2 := by rw [lcs_one, commutator_eq]
  have cK2 : Nat.card K2 = 8 := card_sub _ _ _ 8 (by decide +kernel)
  have d3nz : ∀ g : W, HasDefect (zpowers g) 3 → g.a ≠ 0 ∨ g.b ≠ 0 ∨ g.c ≠ 0 := by
    intro g h
    by_contra hh
    simp only [not_or, not_not] at hh
    have : zpowers g ≤ upperCentralSeries W 2 := by rw [upper2, zpowers_le]; exact hh
    have := h.2 2 (small_in_Z2 _ this)
    omega
  have partA : IsNilpotent W ∧ nilpotencyClass W = 3 ∧ (∀ H : Subgroup W, IsChain H 3) ∧
      center W = zpowers E14 ∧ (⊤ : Subgroup W).lowerCentralSeries 2 = zpowers E14 ∧
      upperCentralSeries W 2 = K2 ∧ (⊤ : Subgroup W).lowerCentralSeries 1 = K2 ∧
      (∀ g : W, g ∈ K2 ↔ g.a = 0 ∧ g.b = 0 ∧ g.c = 0) ∧ Nat.card (center W) = 2 ∧ Nat.card K2 = 8 ∧
      (∀ C : Subgroup W, C ≤ upperCentralSeries W 1 → IsChain C 1) ∧
      (∀ C : Subgroup W, C ≤ upperCentralSeries W 2 → IsChain C 2) ∧
      (∀ g : W, HasDefect (zpowers g) 3 → g.a ≠ 0 ∨ g.b ≠ 0 ∨ g.c ≠ 0) := by
    refine ⟨class3.1, class3.2, chain3, center_eq_E14, lcs2_eq, upper2, l1, fun _ => Iff.rfl, cz, cK2,
      fun C h => ?_, fun C h => small_in_Z2 C h, d3nz⟩
    rw [upperCentralSeries_one] at h
    refine (chain_one C).2 ⟨fun n hn g => ?_⟩
    rw [mem_center_iff.1 (h hn) g, mul_inv_cancel_right]; exact hn
  -- (b)
  have ox : orderOf x = 4 := by
    rw [← Nat.card_zpowers, order_el]; decide
  have ow : orderOf w = 2 := by
    rw [← Nat.card_zpowers, order_el]; decide
  have xK1 : x ∈ K1 := show x.a = x.b ∧ x.c = 0 by decide
  have K21 : K2 ≤ K1 := fun g (h : g.a = 0 ∧ g.b = 0 ∧ g.c = 0) =>
    ⟨h.1.trans h.2.1.symm, h.2.2⟩
  have K1eq : K1 = zpowers x ⊔ K2 := by
    apply le_antisymm
    · intro g hg
      have : ∀ g : W, g.a = g.b ∧ g.c = 0 → (g.a = 0 ∧ g.b = 0 ∧ g.c = 0) ∨
          ((x⁻¹ * g).a = 0 ∧ (x⁻¹ * g).b = 0 ∧ (x⁻¹ * g).c = 0) := by decide +kernel
      rcases this g hg with h | h
      · exact Subgroup.mem_sup_right (show g ∈ K2 from h)
      · have : g = x * (x⁻¹ * g) := by group
        rw [this]
        exact mul_mem (Subgroup.mem_sup_left (mem_zpowers _)) (Subgroup.mem_sup_right (show x⁻¹ * g ∈ K2 from h))
    · exact sup_le (zpowers_le.2 xK1) K21
  have K1n : K1.Normal := by
    refine ⟨fun n hn g => ?_⟩
    have : ∀ n g : W, n.a = n.b ∧ n.c = 0 → (g * n * g⁻¹).a = (g * n * g⁻¹).b ∧
        (g * n * g⁻¹).c = 0 := by decide +kernel
    exact this n g hn
  have Kxeq : Kx = closure {x, E14} := by
    apply le_antisymm
    · intro g hg
      have : ∀ g : W, g.a = g.b ∧ g.c = 0 ∧ g.e = 0 → ∃ i : Fin 4, ∃ k : Fin 2,
          g = x ^ (i : ℕ) * E14 ^ (k : ℕ) := by decide +kernel
      obtain ⟨i, k, e⟩ := this g hg
      rw [e]
      exact mul_mem (pow_mem (subset_closure (by simp)) _) (pow_mem (subset_closure (by simp)) _)
    · rw [closure_le]
      rintro g (rfl | rfl)
      · exact show x.a = x.b ∧ x.c = 0 ∧ x.e = 0 by decide
      · exact show E14.a = E14.b ∧ E14.c = 0 ∧ E14.e = 0 by decide
  have H_Kx : zpowers x ≤ Kx := zpowers_le.2 (show x.a = x.b ∧ x.c = 0 ∧ x.e = 0 by decide)
  have K1_N : K1 ≤ normalizer (Kx : Set W) := by
    intro c hc
    refine Subgroup.mem_normalizer_fintype fun n hn => ?_
    have : ∀ c n : W, c.a = c.b ∧ c.c = 0 → n.a = n.b ∧ n.c = 0 ∧ n.e = 0 →
        (c * n * c⁻¹).a = (c * n * c⁻¹).b ∧ (c * n * c⁻¹).c = 0 ∧ (c * n * c⁻¹).e = 0 := by
      decide +kernel
    exact this c n hc hn
  have Kx_N : Kx ≤ normalizer (zpowers x : Set W) := by
    intro c hc
    refine Subgroup.mem_normalizer_fintype fun n hn => ?_
    have : ∀ c n : W, c.a = c.b ∧ c.c = 0 ∧ c.e = 0 → (n = 1 ∨ n = x ∨ n = x * x ∨ n = x⁻¹) →
        (c * n * c⁻¹ = 1 ∨ c * n * c⁻¹ = x ∨ c * n * c⁻¹ = x * x ∨ c * n * c⁻¹ = x⁻¹) := by
      decide +kernel
    exact (mem_zp _ _).2 (this c n hc ((mem_zp _ _).1 hn))
  have n1 : ncl (zpowers x) ⊤ = K1 := by
    refine le_antisymm (ncl_le_of_normal (zpowers_le.2 xK1)
      (normalizer_eq_top_iff.2 K1n).ge) ?_
    have gen : ∀ (g : W) (h : W), h ∈ zpowers x → g * h * g⁻¹ ∈ ncl (zpowers x) ⊤ :=
      fun g h hh => subset_closure ⟨g, mem_top _, h, hh, rfl⟩
    have m1 : x ∈ ncl (zpowers x) ⊤ := le_ncl _ _ (mem_zpowers _)
    have e24 : E24 ∈ ncl (zpowers x) ⊤ := by
      have e : E24 = (E12 * x⁻¹ * E12⁻¹) * ((E12 * E34) * x * (E12 * E34)⁻¹) := by decide +kernel
      rw [e]; exact mul_mem (gen _ _ (inv_mem (mem_zpowers _))) (gen _ _ (mem_zpowers _))
    have e14 : E14 ∈ ncl (zpowers x) ⊤ := by
      have e : E14 = (x⁻¹ * (E34 * x * E34⁻¹)) * E24 := by decide +kernel
      rw [e]; exact mul_mem (mul_mem (inv_mem m1) (gen _ _ (mem_zpowers _))) e24
    have e13 : E13 ∈ ncl (zpowers x) ⊤ := by
      have e : E13 = x * x := by decide +kernel
      rw [e]; exact mul_mem m1 m1
    rw [K1eq]
    refine sup_le (zpowers_le.2 m1) fun g hg => ?_
    have : ∀ z : W, z.a = 0 ∧ z.b = 0 ∧ z.c = 0 → ∃ i j k : Fin 2,
        z = E13 ^ (i : ℕ) * E24 ^ (j : ℕ) * E14 ^ (k : ℕ) := by decide +kernel
    obtain ⟨i, j, k, e⟩ := this g hg
    rw [e]
    exact mul_mem (mul_mem (pow_mem e13 _) (pow_mem e24 _)) (pow_mem e14 _)
  have n2 : ncl (zpowers x) K1 = Kx := by
    refine le_antisymm (ncl_le_of_normal H_Kx K1_N) ?_
    have m1 : x ∈ ncl (zpowers x) K1 := le_ncl _ _ (mem_zpowers _)
    have e14 : E14 ∈ ncl (zpowers x) K1 := by
      have e : E14 = x⁻¹ * (E24 * x * E24⁻¹) := by decide +kernel
      rw [e]
      exact mul_mem (inv_mem m1) (subset_closure
        ⟨E24, show E24.a = E24.b ∧ E24.c = 0 by decide, x, mem_zpowers _, rfl⟩)
    have : closure {x, E14} ≤ ncl (zpowers x) K1 := by
      rw [closure_le]
      rintro g (rfl | rfl)
      · exact m1
      · exact e14
    exact Kxeq.le.trans this
  have n3 : ncl (zpowers x) Kx = zpowers x :=
    le_antisymm (ncl_le_of_normal le_rfl Kx_N) (le_ncl _ _)
  have Kxab : ∀ g ∈ Kx, ∀ h ∈ Kx, g * h = h * g := by
    intro g hg h hh
    have : ∀ g h : W, g.a = g.b ∧ g.c = 0 ∧ g.e = 0 → h.a = h.b ∧ h.c = 0 ∧ h.e = 0 →
        g * h = h * g := by decide +kernel
    exact this g h hg hh
  have dx : HasDefect (zpowers x) 3 := by
    have := (defect_steps x).1
    rwa [show dE (code x) = 3 by decide] at this
  have sx : Steps (zpowers x) 3 := by
    have := (defect_steps x).2
    rwa [show sE (code x) = 3 by decide] at this
  have dw : HasDefect (zpowers w) 2 := by
    have := (defect_steps w).1
    rwa [show dE (code w) = 2 by decide] at this
  have sw : Steps (zpowers w) 3 := by
    have := (defect_steps w).2
    rwa [show sE (code w) = 3 by decide] at this
  -- (c)
  have Roweq : Row = closure {E12, E13, E14} := by
    apply le_antisymm
    · intro g hg
      have : ∀ g : W, g.b = 0 ∧ g.c = 0 ∧ g.e = 0 → ∃ i j k : Fin 2,
          g = E12 ^ (i : ℕ) * E13 ^ (j : ℕ) * E14 ^ (k : ℕ) := by decide +kernel
      obtain ⟨i, j, k, e⟩ := this g hg
      rw [e]
      exact mul_mem (mul_mem (pow_mem (subset_closure (by simp)) _)
        (pow_mem (subset_closure (by simp)) _)) (pow_mem (subset_closure (by simp)) _)
    · rw [closure_le]
      rintro g (rfl | rfl | rfl)
      · exact show E12.b = 0 ∧ E12.c = 0 ∧ E12.e = 0 by decide
      · exact show E13.b = 0 ∧ E13.c = 0 ∧ E13.e = 0 by decide
      · exact show E14.b = 0 ∧ E14.c = 0 ∧ E14.e = 0 by decide
  have nw : ncl (zpowers w) ⊤ = Row := by
    have Rn : Row.Normal := by
      refine ⟨fun n hn g => ?_⟩
      have : ∀ n g : W, n.b = 0 ∧ n.c = 0 ∧ n.e = 0 → (g * n * g⁻¹).b = 0 ∧
          (g * n * g⁻¹).c = 0 ∧ (g * n * g⁻¹).e = 0 := by decide +kernel
      exact this n g hn
    refine le_antisymm (ncl_le_of_normal (zpowers_le.2 (show w.b = 0 ∧ w.c = 0 ∧ w.e = 0 by decide))
      (normalizer_eq_top_iff.2 Rn).ge) ?_
    have gen : ∀ g : W, g * w * g⁻¹ ∈ ncl (zpowers w) ⊤ :=
      fun g => subset_closure ⟨g, mem_top _, w, mem_zpowers _, rfl⟩
    have m1 : w ∈ ncl (zpowers w) ⊤ := le_ncl _ _ (mem_zpowers _)
    have e13 : E13 ∈ ncl (zpowers w) ⊤ := by
      have e : E13 = w * (E23 * w * E23⁻¹) := by decide +kernel
      rw [e]; exact mul_mem m1 (gen _)
    have e14 : E14 ∈ ncl (zpowers w) ⊤ := by
      have e : E14 = w * (E24 * w * E24⁻¹) := by decide +kernel
      rw [e]; exact mul_mem m1 (gen _)
    have : closure {E12, E13, E14} ≤ ncl (zpowers w) ⊤ := by
      rw [closure_le]
      rintro g (rfl | rfl | rfl)
      · exact m1
      · exact e13
      · exact e14
    exact Roweq.le.trans this
  have Rab : ∀ g ∈ Row, ∀ h ∈ Row, g * h = h * g := by
    intro g hg h hh
    have : ∀ g h : W, g.b = 0 ∧ g.c = 0 ∧ g.e = 0 → h.b = 0 ∧ h.c = 0 ∧ h.e = 0 →
        g * h = h * g := by decide +kernel
    exact this g h hg hh
  -- (d)
  have dOf : ∀ (g : W) (d : ℕ), HasDefect (zpowers g) d ↔ dE (code g) = d := fun g d =>
    ⟨fun h => defect_unique (defect_steps g).1 h, fun e => e ▸ (defect_steps g).1⟩
  have sOf : ∀ (g : W) (d : ℕ), Steps (zpowers g) d ↔ sE (code g) = d := fun g d =>
    ⟨fun h => steps_unique (defect_steps g).2 h, fun e => e ▸ (defect_steps g).2⟩
  have zc : ∀ g : W, zpowers g = ⊥ ↔ code g = 0 := fun g => by
    rw [zpowers_eq_bot, ← code_one, code_inj]
  have z14 : ∀ g : W, zpowers g = zpowers E14 ↔ code g = 32 := by
    intro g
    have h32 : code g = 32 ↔ g = E14 := by
      rw [show (32 : ℕ) = code E14 by decide, code_inj]
    rw [h32]
    refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
    have m : g ∈ zpowers E14 := e ▸ mem_zpowers g
    have : ∀ g : W, (g = 1 ∨ g = E14 ∨ g = E14 * E14 ∨ g = E14⁻¹) → g ≠ 1 → g = E14 := by
      decide +kernel
    refine this g ((mem_zp _ _).1 m) fun h1 => ?_
    rw [h1, zpowers_one_eq_bot, eq_comm, zpowers_eq_bot] at e
    exact absurd e (by decide)
  have total : Nat.card {C : Subgroup W // IsCyclic C} = 46 := by
    have := count (fun _ => True) (fun _ => True) (fun _ => Iff.rfl) 46 (by decide +kernel)
    simpa using this
  refine ⟨⟨toMat_inj, toMat_range, card⟩, partA,
    ⟨ox, by decide +kernel, by decide, by decide +kernel, by decide +kernel, by decide +kernel, n1, K1eq,
      card_sub _ _ _ 16 (by decide +kernel), n2, Kxeq, card_sub _ _ _ 8 (by decide +kernel), Kxab, n3,
      dx, by decide +kernel,
      tower_sub x 1 _ _ _ (by decide +kernel), tower_sub x 2 _ _ _ (by decide +kernel), sx.1,
      by rw [order_el]; decide, card_sub _ _ _ 16 (by decide +kernel),
      card_sub _ _ _ 32 (by decide +kernel), sx⟩,
    ⟨ow, by decide +kernel, by decide +kernel, by decide +kernel, nw, Roweq,
      card_sub _ _ _ 8 (by decide +kernel), Rab, dw,
      tower_sub w 1 _ _ _ (by decide +kernel), tower_sub w 2 _ _ _ (by decide +kernel), sw.1,
      by rw [order_el]; decide, card_sub _ _ _ 16 (by decide +kernel),
      card_sub _ _ _ 32 (by decide +kernel), sw, fun G _ H j h => chain_of_tower H j h⟩,
    total, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine count (fun C => C = ⊥ ∧ HasDefect C 1 ∧ Steps C 1)
      (fun n => n = 0 ∧ dE n = 1 ∧ sE n = 1) (fun g => ?_) 1 (by decide +kernel)
    rw [zc, dOf, sOf]
  · refine count (fun C => C = zpowers E14 ∧ Nat.card C = 2 ∧ HasDefect C 1 ∧ Steps C 1)
      (fun n => n = 32 ∧ ordN n = 2 ∧ dE n = 1 ∧ sE n = 1) (fun g => ?_) 1 (by decide +kernel)
    rw [z14, order_el, dOf, sOf]
  · intro row hrow
    refine count (fun C => Nat.card C = row.1 ∧ ¬ C ≤ center W ∧ HasDefect C row.2.1 ∧
        Steps C row.2.2.1)
      (fun n => ordN n = row.1 ∧ ¬ (n = 0 ∨ n = 32) ∧ dE n = row.2.1 ∧ sE n = row.2.2.1)
      (fun g => by rw [order_el, central_el, dOf, sOf]) _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl <;> decide +kernel
  · intro g
    rw [dOf]
    have : ∀ g : W, dE (code g) = 3 ↔ g.b = 1 ∧ (g.a = 1 ∨ g.c = 1) := by decide +kernel
    exact this g
  · intro g h
    rw [← Nat.card_zpowers, order_el]
    rw [dOf] at h
    have : ∀ g : W, dE (code g) = 3 → ordN (code g) = 4 := by decide +kernel
    exact this g h
  · intro g
    have key : (∃ d s, HasDefect (zpowers g) d ∧ Steps (zpowers g) s ∧ d < s) ↔
        dE (code g) < sE (code g) := by
      constructor
      · rintro ⟨d, t, h1, h2, h3⟩
        rwa [(dOf g d).1 h1, (sOf g t).1 h2]
      · intro h
        exact ⟨_, _, (defect_steps g).1, (defect_steps g).2, h⟩
    rw [key, ← Nat.card_zpowers, order_el]
    have : ∀ g : W, dE (code g) < sE (code g) ↔
        ordN (code g) = 2 ∧ g.b = 0 ∧ (g.a = 1 ∨ g.c = 1) ∧ g ≠ E14 := by decide +kernel
    exact this g

end Arche.Lessons.Sol.L6.B30
