import Mathlib
import Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest

/-!
Witnesses of false claims about Sylow subgroups (batch B25).
-/

namespace Arche.Lessons.Sol.L5.B25

open Subgroup Equiv

lemma mem_zpowers_of_sq {G : Type*} [Group G] {a x : G} (ha : a * a = 1) :
    x ∈ zpowers a ↔ x = 1 ∨ x = a := by
  constructor
  · rintro ⟨m, rfl⟩
    have h2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two]; exact ha
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · left
      show a ^ m = 1
      rw [hk, ← two_mul, zpow_mul, h2, one_zpow]
    · right
      show a ^ m = a
      rw [hk, zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    exacts [one_mem _, mem_zpowers _]

/-! ### The infinite dihedral group -/

def ρ (k : ℤ) : DihedralGroup 0 := DihedralGroup.sr k
def τ (k : ℤ) : DihedralGroup 0 := DihedralGroup.r k

lemma ρ_ρ (k l : ℤ) : ρ k * ρ l = τ (l - k) := rfl
lemma τ_ρ (a k : ℤ) : τ a * ρ k = ρ (k - a) := rfl
lemma ρ_τ (a k : ℤ) : ρ k * τ a = ρ (k + a) := rfl
lemma τ_τ (a k : ℤ) : τ a * τ k = τ (a + k) := rfl
lemma τ_inv (a : ℤ) : (τ a)⁻¹ = τ (-a) := rfl
lemma ρ_inv (a : ℤ) : (ρ a)⁻¹ = ρ a := rfl
lemma τ_zero : τ 0 = 1 := rfl

def dmap : DihedralGroup 0 → Perm ℤ
  | .r i => Equiv.subRight (show ℤ from i)
  | .sr i => Equiv.subLeft (show ℤ from i)

def dhom : DihedralGroup 0 →* Perm ℤ :=
  MonoidHom.mk' dmap (by
    rintro (i | i) (j | j) <;> refine Equiv.ext fun x => ?_
    · change x - ((show ℤ from i) + (show ℤ from j)) = x - (show ℤ from j) - (show ℤ from i)
      omega
    · change (show ℤ from j) - (show ℤ from i) - x = (show ℤ from j) - x - (show ℤ from i)
      omega
    · change (show ℤ from i) + (show ℤ from j) - x = (show ℤ from i) - (x - (show ℤ from j))
      omega
    · change x - ((show ℤ from j) - (show ℤ from i)) = (show ℤ from i) - ((show ℤ from j) - x)
      omega)

lemma sr_sq (k : ZMod 0) : (DihedralGroup.sr k) * (DihedralGroup.sr k) = 1 :=
  DihedralGroup.sr_mul_self k

lemma r_order (k : ℤ) (hk : k ≠ 0) : orderOf (τ k) = 0 := by
  rw [orderOf_eq_zero_iff']
  intro m hm h
  have h1 := congrArg (fun g => dhom g 0) h
  have h2 : (τ k) ^ m = τ (k * (m : ℤ) : ℤ) := by
    clear h h1 hm
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, mul_zero, τ_zero]
    | succ m ih =>
      rw [pow_succ, ih, τ_τ]
      exact congrArg τ (by push_cast; ring)
  simp only [h2, map_one, Perm.one_apply] at h1
  change (0:ℤ) - k * (m:ℤ) = 0 at h1
  have : k * (m:ℤ) = 0 := by omega
  rcases mul_eq_zero.mp this with h | h
  · exact hk h
  · omega

lemma sr_order (k : ℤ) : orderOf (ρ k) = 2 :=
  DihedralGroup.orderOf_sr _

lemma pgroup_sr (k : ℤ) : IsPGroup 2 (zpowers (ρ k)) :=
  IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, sr_order, pow_one])

lemma two_group_facts (H : Subgroup (DihedralGroup 0)) (hH : IsPGroup 2 H) :
    (∀ k : ℤ, τ k ∈ H → k = 0) ∧
    (∀ k l : ℤ, ρ k ∈ H → ρ l ∈ H → k = l) := by
  have h1 : ∀ k : ℤ, τ k ∈ H → k = 0 := by
    intro k hk
    by_contra h
    obtain ⟨m, hm⟩ := hH ⟨_, hk⟩
    have hm' : (τ k) ^ (2 ^ m) = 1 := by
      simpa using congrArg Subtype.val hm
    exact (orderOf_eq_zero_iff'.mp (r_order k h)) (2 ^ m) (by positivity) hm'
  refine ⟨h1, fun k l hk hl => ?_⟩
  have := mul_mem hk hl
  rw [ρ_ρ] at this
  have := h1 (l - k : ℤ) this
  omega

lemma sylow_iff (P : Sylow 2 (DihedralGroup 0)) :
    ∃ k : ℤ, (P : Subgroup (DihedralGroup 0)) = zpowers (ρ k) := by
  have hf := two_group_facts P P.isPGroup
  have hex : ∃ k : ℤ, ρ k ∈ (P : Subgroup (DihedralGroup 0)) := by
    by_contra h
    have hb : (P : Subgroup (DihedralGroup 0)) = ⊥ := by
      rw [eq_bot_iff]
      rintro (i | i) hx
      · have := hf.1 i hx
        rw [mem_bot]
        show DihedralGroup.r i = DihedralGroup.r 0
        exact congrArg _ this
      · exact (h ⟨i, hx⟩).elim
    have := P.maximal_isPGroup.2 (pgroup_sr 0) (by rw [hb]; exact bot_le)
    apply h
    exact ⟨0, this (mem_zpowers _)⟩
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, le_antisymm ?_ (zpowers_le.mpr hk)⟩
  rintro (i | i) hx
  · have := hf.1 i hx
    have e : (DihedralGroup.r i : DihedralGroup 0) = 1 := congrArg τ this
    rw [e]; exact one_mem _
  · have := hf.2 i k hx hk
    have e : (DihedralGroup.sr i : DihedralGroup 0) = ρ k :=
      congrArg ρ this
    rw [e]; exact mem_zpowers _

lemma max_sr (k : ℤ) : ∀ Q : Subgroup (DihedralGroup 0), IsPGroup 2 Q →
    zpowers (ρ k) ≤ Q → Q = zpowers (ρ k) := by
  intro Q hQ hle
  obtain ⟨P, hP⟩ := hQ.exists_le_sylow
  obtain ⟨l, hl⟩ := sylow_iff P
  have hk : ρ k ∈ zpowers (ρ l) :=
    hl ▸ hP (hle (mem_zpowers _))
  have e : k = l := (two_group_facts _ (pgroup_sr l)).2 k l hk (mem_zpowers _)
  subst e
  exact le_antisymm (hl ▸ hP) hle

lemma conj_zpowers {G : Type*} [Group G] (g a : G) :
    (zpowers a).map (MulAut.conj g).toMonoidHom = zpowers (g * a * g⁻¹) := by
  rw [MonoidHom.map_zpowers]; rfl

lemma conj_r (a k : ℤ) : τ (-a) * ρ k *
    (τ (-a))⁻¹ = ρ (k + 2 * a) := by
  rw [τ_inv, τ_ρ, ρ_τ]
  exact congrArg ρ (by omega)

lemma conj_sr (b k : ℤ) : ρ b * ρ k *
    (ρ b)⁻¹ = ρ (2 * b - k) := by
  rw [ρ_inv, ρ_ρ, τ_ρ]
  exact congrArg ρ (by omega)

lemma sr_zpowers_inj (k l : ℤ)
    (h : zpowers (ρ k) = zpowers (ρ l)) : k = l :=
  (two_group_facts _ (pgroup_sr l)).2 k l (h ▸ mem_zpowers _) (mem_zpowers _)

lemma conj_class (g : DihedralGroup 0) (k : ℤ) :
    ∃ m : ℤ, (zpowers (ρ k)).map (MulAut.conj g).toMonoidHom =
      zpowers (ρ m) ∧ (2:ℤ) ∣ m - k := by
  rcases g with (i | i)
  · have e : (DihedralGroup.r i : DihedralGroup 0) =
        τ (-(-(show ℤ from i))) := by
      exact congrArg τ (neg_neg (show ℤ from i)).symm
    refine ⟨k + 2 * -(show ℤ from i), ?_, ⟨-(show ℤ from i), by ring⟩⟩
    rw [conj_zpowers, e, conj_r]
  · refine ⟨2 * (show ℤ from i) - k, ?_, ⟨(show ℤ from i) - k, by ring⟩⟩
    have := conj_sr (show ℤ from i) k
    rw [conj_zpowers]
    exact congrArg zpowers this

/-- `grp.sylow.false-conjugacy-in-infinite-groups.witness` -/
theorem infiniteDihedral :
    (Function.Injective dhom ∧ (∀ k x : ℤ, dhom (ρ k) x = k - x) ∧
      (∀ k x : ℤ, dhom (τ k) x = x - k)) ∧
    (∀ k : ℤ, k ≠ 0 → orderOf (τ k) = 0) ∧
    (∀ k : ℤ, orderOf (ρ k) = 2) ∧
    (∀ k l : ℤ, ρ k * ρ l = τ (l - k) ∧
      (k ≠ l → orderOf (ρ k * ρ l) = 0)) ∧
    (∀ H : Subgroup (DihedralGroup 0), IsPGroup 2 H →
      (∀ k : ℤ, τ k ∈ H → k = 0) ∧
      (∀ k l : ℤ, ρ k ∈ H → ρ l ∈ H → k = l)) ∧
    (∀ H : Subgroup (DihedralGroup 0),
      (IsPGroup 2 H ∧ ∀ Q : Subgroup (DihedralGroup 0), IsPGroup 2 Q → H ≤ Q → Q = H) ↔
        ∃ k : ℤ, H = zpowers (ρ k)) ∧
    (∀ a k : ℤ, τ (-a) * ρ k * (τ (-a))⁻¹ =
      ρ (k + 2 * a)) ∧
    (∀ b k : ℤ, ρ b * ρ k * (ρ b)⁻¹ =
      ρ (2 * b - k)) ∧
    (∀ g : DihedralGroup 0, (zpowers (ρ (0:ℤ))).map (MulAut.conj g).toMonoidHom ≠
      zpowers (ρ (1:ℤ))) ∧
    (∀ k : ℤ, ∃ j : ℤ, (j = 0 ∨ j = 1) ∧ ∃ g : DihedralGroup 0,
      (zpowers (ρ j)).map (MulAut.conj g).toMonoidHom =
        zpowers (ρ k)) ∧
    (∀ j : ℤ, {K : Subgroup (DihedralGroup 0) | ∃ g : DihedralGroup 0,
      (zpowers (ρ j)).map (MulAut.conj g).toMonoidHom = K}.Infinite) ∧
    (∀ g : DihedralGroup 0,
      let K := (zpowers (ρ (0:ℤ))).map (MulAut.conj g).toMonoidHom
      let c := (MulAut.conj (ρ (1:ℤ))).toMonoidHom
      K.map c ≠ K ∧ (K.map c).map c = K) ∧
    ¬ (∀ (G : Type) [Group G] (P Q : Sylow 2 G), ∃ g : G, g • P = Q) := by
  have h01 : ∀ g : DihedralGroup 0,
      (zpowers (ρ (0:ℤ))).map (MulAut.conj g).toMonoidHom ≠
      zpowers (ρ (1:ℤ)) := by
    intro g h
    obtain ⟨m, hm, hd⟩ := conj_class g 0
    have := sr_zpowers_inj _ _ (hm.symm.trans h)
    omega
  refine ⟨⟨?_, fun _ _ => rfl, fun _ _ => rfl⟩, r_order, sr_order, ?_, two_group_facts, ?_,
    conj_r, conj_sr, h01, ?_, ?_, ?_, ?_⟩
  · rintro (i | i) (j | j) h
    · have := congrArg (fun f : Perm ℤ => f 0) h
      change (0:ℤ) - (show ℤ from i) = 0 - (show ℤ from j) at this
      exact congrArg τ (show (show ℤ from i) = (show ℤ from j) by omega)
    · have a := congrArg (fun f : Perm ℤ => f 0) h
      have b := congrArg (fun f : Perm ℤ => f 1) h
      change (0:ℤ) - (show ℤ from i) = (show ℤ from j) - 0 at a
      change (1:ℤ) - (show ℤ from i) = (show ℤ from j) - 1 at b
      omega
    · have a := congrArg (fun f : Perm ℤ => f 0) h
      have b := congrArg (fun f : Perm ℤ => f 1) h
      change (show ℤ from i) - 0 = (0:ℤ) - (show ℤ from j) at a
      change (show ℤ from i) - 1 = (1:ℤ) - (show ℤ from j) at b
      omega
    · have := congrArg (fun f : Perm ℤ => f 0) h
      change (show ℤ from i) - 0 = (show ℤ from j) - (0:ℤ) at this
      exact congrArg ρ (show (show ℤ from i) = (show ℤ from j) by omega)
  · intro k l
    have e : ρ k * ρ l = τ (l - k) :=
      ρ_ρ _ _
    exact ⟨e, fun h => e ▸ r_order _ (by omega)⟩
  · intro H
    constructor
    · rintro ⟨hH, hmax⟩
      obtain ⟨P, hP⟩ := hH.exists_le_sylow
      obtain ⟨k, hk⟩ := sylow_iff P
      exact ⟨k, (hmax P P.isPGroup hP).symm.trans hk⟩
    · rintro ⟨k, rfl⟩
      exact ⟨pgroup_sr k, max_sr k⟩
  · intro k
    have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
    refine ⟨k % 2, hk, τ (-(k/2)), ?_⟩
    rw [conj_zpowers, conj_r]
    exact congrArg zpowers (congrArg ρ
      (show (k % 2 + 2 * (k/2) : ℤ) = k by omega))
  · intro j
    have hinj : Function.Injective (fun a : ℤ => zpowers (ρ (j + 2 * a))) := by
      intro a b h
      have := sr_zpowers_inj _ _ h
      omega
    refine Set.Infinite.mono ?_ (Set.infinite_range_of_injective hinj)
    rintro _ ⟨a, rfl⟩
    exact ⟨τ (-a), by rw [conj_zpowers, conj_r]⟩
  · intro g K c
    obtain ⟨m, hm, hd⟩ := conj_class g 0
    have h1 : K.map c = zpowers (ρ (2 - m)) := by
      simp only [K, c]
      rw [hm, conj_zpowers, conj_sr]
      exact congrArg zpowers (congrArg ρ (show (2 * 1 - m : ℤ) = 2 - m by omega))
    constructor
    · rw [h1]; simp only [K]; rw [hm]
      intro h
      have := sr_zpowers_inj _ _ h
      omega
    · rw [h1]; simp only [K, c]
      rw [hm, conj_zpowers, conj_sr]
      exact congrArg zpowers (congrArg ρ (show (2 * 1 - (2 - m) : ℤ) = m by omega))
  · intro h
    obtain ⟨P, hP⟩ := (pgroup_sr 0).exists_le_sylow
    obtain ⟨Q, hQ⟩ := (pgroup_sr 1).exists_le_sylow
    have eP : (P : Subgroup (DihedralGroup 0)) = zpowers (ρ (0:ℤ)) :=
      max_sr 0 P P.isPGroup hP
    have eQ : (Q : Subgroup (DihedralGroup 0)) = zpowers (ρ (1:ℤ)) :=
      max_sr 1 Q Q.isPGroup hQ
    obtain ⟨g, hg⟩ := h (DihedralGroup 0) P Q
    apply h01 g
    rw [← eP, ← eQ, ← hg]
    rfl

/-! ### Conjugates of a `p`-subgroup -/

def conjugates {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K | ∃ g : G, H.map (MulAut.conj g).toMonoidHom = K}

lemma conjugates_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    (conjugates H).ncard = 1 := by
  have h : conjugates H = {H} := by
    have e : ∀ g : G, H.map (MulAut.conj g).toMonoidHom = H := by
      intro g
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact (‹H.Normal›).conj_mem y hy g
      · intro hx
        refine ⟨g⁻¹ * x * g, ?_, by simp [mul_assoc]⟩
        simpa using (‹H.Normal›).conj_mem x hx g⁻¹
    ext K
    constructor
    · rintro ⟨g, rfl⟩; exact e g
    · rintro rfl; exact ⟨1, e 1⟩
  rw [h, Set.ncard_singleton]

lemma conjugates_sylow {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) :
    (conjugates (P : Subgroup G)).ncard % p = 1 := by
  have h : conjugates (P : Subgroup G) = Set.range (fun Q : Sylow p G => (Q : Subgroup G)) := by
    ext K
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨g • P, rfl⟩
    · rintro ⟨Q, rfl⟩
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
      exact ⟨g, by rw [← hg]; rfl⟩
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ (fun a b h => Sylow.ext h),
    Set.ncard_univ]
  have := card_sylow_modEq_one p G
  rw [Nat.ModEq, Nat.one_mod_eq_one.mpr (Fact.out : p.Prime).one_lt.ne'] at this
  exact this

/-- In a group of order below `8`, a `p`-subgroup is normal or has the full power of `p`. -/
lemma small_dichotomy {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8) {p : ℕ}
    [hp : Fact p.Prime] (H : Subgroup G) (hH : IsPGroup p H) :
    H.Normal ∨ Nat.card H = p ^ (Nat.card G).factorization p := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hpos : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hdvd : p ^ k ∣ Nat.card G := hk ▸ H.card_subgroup_dvd_card
  have hle : k ≤ (Nat.card G).factorization p :=
    (hp.out.pow_dvd_iff_le_factorization hpos).mp hdvd
  rcases eq_or_lt_of_le hle with h | h
  · right; rw [hk, h]
  left
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · have : H = ⊥ := Subgroup.card_eq_one.mp (by simpa using hk)
    rw [this]; infer_instance
  have hd2 : p ^ (k+1) ∣ Nat.card G := (hp.out.pow_dvd_iff_le_factorization hpos).mpr h
  have h7 : p ^ (k+1) < 8 := lt_of_le_of_lt (Nat.le_of_dvd Nat.card_pos hd2) hG
  have hp2 := hp.out.two_le
  have hk1 : k = 1 := by
    by_contra hne
    have : 2 ^ 3 ≤ p ^ (k+1) :=
      le_trans (Nat.pow_le_pow_right two_pos (by omega)) (Nat.pow_le_pow_left hp2 _)
    omega
  subst hk1
  have hp2' : p = 2 := by
    by_contra hne
    have : 3 ^ 2 ≤ p ^ (1+1) := Nat.pow_le_pow_left (by omega) _
    omega
  subst hp2'
  have h4 : Nat.card G = 4 := by
    have h1 : 4 ∣ Nat.card G := by simpa using hd2
    have h2 : Nat.card G ≠ 0 := hpos
    omega
  apply Subgroup.normal_of_index_eq_two
  have := H.card_mul_index
  rw [hk, h4] at this
  omega

lemma small_count {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8) {p : ℕ}
    [hp : Fact p.Prime] (H : Subgroup G) (hH : IsPGroup p H) :
    (conjugates H).ncard % p = 1 := by
  rcases small_dichotomy hG H hH with h | h
  · rw [conjugates_normal H]
    exact Nat.one_mod_eq_one.mpr hp.out.one_lt.ne'
  · exact conjugates_sylow (Sylow.ofCard H h)

lemma small_nonabelian {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8)
    (hc : ¬ ∀ a b : G, a * b = b * a) : Nonempty (G ≃* Perm (Fin 3)) := by
  have hpos : 0 < Nat.card G := Nat.card_pos
  have h6 : Nat.card G = 6 := by
    by_contra h6
    apply hc
    have cyc : ∀ p : ℕ, p.Prime → Nat.card G = p → ∀ a b : G, a * b = b * a := by
      intro p hp h a b
      have : Fact p.Prime := ⟨hp⟩
      have := isCyclic_of_prime_card h
      let := IsCyclic.commGroup (α := G)
      exact mul_comm a b
    have : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
        Nat.card G = 5 ∨ Nat.card G = 7 := by omega
    rcases this with h | h | h | h | h | h
    · intro a b
      have := (Nat.card_eq_one_iff_unique.mp h).1
      exact Subsingleton.elim _ _
    · exact cyc 2 Nat.prime_two h
    · exact cyc 3 Nat.prime_three h
    · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let := IsPGroup.commGroupOfCardEqPrimeSq (G := G) (p := 2) (by rw [h]; rfl)
      intro a b
      exact mul_comm a b
    · exact cyc 5 Nat.prime_five h
    · exact cyc 7 (by norm_num) h
  rcases Arche.Lessons.Astra.ClassificationOrdersUpTo1.SixLargest.six h6 with ⟨⟨e⟩⟩ | h
  · exact (hc fun a b => e.injective (by rw [map_mul, map_mul, mul_comm])).elim
  · exact h

lemma six_nontrivial {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6) {p : ℕ}
    [hp : Fact p.Prime] (H : Subgroup G) (hH : IsPGroup p H) (hne : H ≠ ⊥) :
    Nat.card H = p ∧ Nat.card H = p ^ (Nat.card G).factorization p := by
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hH
  have hdvd : p ^ k ∣ 6 := hG ▸ hk ▸ H.card_subgroup_dvd_card
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hne (Subgroup.card_eq_one.mp (by simpa using hk))
  have hk1 : k = 1 := by
    by_contra h
    have h2 : p * p ∣ 6 := dvd_trans (by rw [← sq]; exact pow_dvd_pow p (by omega)) hdvd
    have : p ≤ 2 := by
      have := Nat.le_of_dvd (by omega) h2
      nlinarith
    have : p = 2 := le_antisymm this hp.out.two_le
    subst this
    omega
  subst hk1
  rw [pow_one] at hk hdvd
  refine ⟨hk, ?_⟩
  have hf : (6:ℕ).factorization p = 1 := by
    have hsq : Squarefree 6 := by
      have : Squarefree (2*3) := (Nat.squarefree_mul (by decide)).mpr
        ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
      exact this
    have h1 := hsq.natFactorization_le_one p
    have h2 : 1 ≤ (6:ℕ).factorization p :=
      (hp.out.dvd_iff_one_le_factorization (by norm_num)).mp hdvd
    omega
  rw [hG, hf, pow_one, hk]

/-- `grp.sylow.false-conjugate-count-of-any-p-subgroup.witness` -/
theorem conjugateCount :
    (let H := zpowers (DihedralGroup.sr (n := 4) 0)
     let K := zpowers (DihedralGroup.sr (n := 4) 2)
     Nat.card (DihedralGroup 4) = 8 ∧ IsPGroup 2 H ∧ conjugates H = {H, K} ∧ H ≠ K ∧
      (conjugates H).ncard = 2 ∧ ¬ (conjugates H).ncard % 2 = 1 ∧
      Commute (DihedralGroup.sr (n := 4) 0) (.sr 2) ∧
      K.map (MulAut.conj (DihedralGroup.sr (n := 4) 0)).toMonoidHom = K ∧ ¬ H ≤ K) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → ∀ (p : ℕ) [Fact p.Prime]
      (H : Subgroup G), IsPGroup p H → (conjugates H).ncard % p = 1) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 8 → (¬ ∀ a b : G, a * b = b * a) →
      Nonempty (G ≃* Perm (Fin 3))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G = 6 → ∀ (p : ℕ) [Fact p.Prime]
      (H : Subgroup G), IsPGroup p H → H ≠ ⊥ →
      Nat.card H = p ∧ Nat.card H = p ^ (Nat.card G).factorization p) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (H : Subgroup G),
      IsPGroup p H → (conjugates H).ncard % p = 1) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have o : ∀ i : ZMod 4, DihedralGroup.sr i * DihedralGroup.sr i = 1 :=
    fun i => DihedralGroup.sr_mul_self i
  have hp : IsPGroup 2 (zpowers (DihedralGroup.sr (n := 4) 0)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, DihedralGroup.orderOf_sr, pow_one])
  have hne : zpowers (DihedralGroup.sr (n := 4) 0) ≠ zpowers (DihedralGroup.sr (n := 4) 2) := by
    intro h
    have : DihedralGroup.sr (n := 4) 2 ∈ zpowers (DihedralGroup.sr (n := 4) 0) :=
      h ▸ mem_zpowers _
    rcases (mem_zpowers_of_sq (o 0)).mp this with h | h
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  have hconj : conjugates (zpowers (DihedralGroup.sr (n := 4) 0)) =
      {zpowers (DihedralGroup.sr (n := 4) 0), zpowers (DihedralGroup.sr (n := 4) 2)} := by
    have key : ∀ g : DihedralGroup 4, g * .sr 0 * g⁻¹ = .sr 0 ∨ g * .sr 0 * g⁻¹ = .sr 2 := by
      decide
    ext L
    constructor
    · rintro ⟨g, rfl⟩
      rw [conj_zpowers]
      rcases key g with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, by rw [conj_zpowers, one_mul, inv_one, mul_one]⟩
      · refine ⟨.r 1, ?_⟩
        rw [conj_zpowers]
        congr 1
  have hcard : (conjugates (zpowers (DihedralGroup.sr (n := 4) 0))).ncard = 2 := by
    rw [hconj, Set.ncard_pair hne]
  refine ⟨?_, fun G _ _ hG p _ H hH => small_count hG H hH,
    fun G _ _ hG hc => small_nonabelian hG hc,
    fun G _ _ hG p _ H hH hne => six_nontrivial hG H hH hne, ?_⟩
  · refine ⟨by rw [DihedralGroup.nat_card], hp, hconj, hne, hcard, by rw [hcard]; decide,
      show _ = _ by decide, ?_, ?_⟩
    · rw [conj_zpowers]; congr 1
    · intro h
      rcases (mem_zpowers_of_sq (o 2)).mp (h (mem_zpowers _)) with h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · intro h
    have := h (DihedralGroup 4) 2 _ hp
    rw [hcard] at this
    exact absurd this (by decide)

/-! ### The converse of the higher-power congruence -/

/-- The sum-free description of the witness family in `D_k`. -/
lemma dk_family (j : ℕ) (hj : 2 ≤ j) :
    let q := 2 ^ j + 1
    let k := 2 ^ (j-1) * q
    Odd q ∧ Nat.card (DihedralGroup k) = 2 ^ j * q ∧
    orderOf (DihedralGroup.r (q : ZMod k)) = 2 ^ (j-1) ∧
    Nat.card (Sylow 2 (DihedralGroup k)) = 2 ^ j + 1 ∧
    Nat.card (Sylow 2 (DihedralGroup k)) ≡ 1 [MOD 2 ^ j] ∧
    (∀ P : Sylow 2 (DihedralGroup k), Nat.card P = 2 ^ j) ∧
    (∀ P Q : Sylow 2 (DihedralGroup k), P ≠ Q →
      (P : Subgroup (DihedralGroup k)) ⊓ (Q : Subgroup (DihedralGroup k)) =
        zpowers (DihedralGroup.r (q : ZMod k)) ∧
      Nat.card ((P : Subgroup (DihedralGroup k)) ⊓ (Q : Subgroup (DihedralGroup k)) :
        Subgroup (DihedralGroup k)) = 2 ^ (j-1)) := by
  intro q k
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hqodd : Odd q := by
    have : Even (2^j) := (Nat.even_pow' (by omega)).mpr even_two
    exact this.add_one
  have hq0 : 0 < q := by positivity
  have h2j : 2 ^ (j-1) * 2 = 2 ^ j := by rw [← pow_succ]; congr 1; omega
  have hk0 : 0 < k := by positivity
  have : NeZero k := ⟨hk0.ne'⟩
  have hcard : Nat.card (DihedralGroup k) = 2 ^ j * q := by
    rw [DihedralGroup.nat_card]
    show 2 * (2 ^ (j-1) * q) = 2 ^ j * q
    rw [← h2j]; ring
  set c : DihedralGroup k := DihedralGroup.r (q : ZMod k) with hc
  have hoc : orderOf c = 2 ^ (j-1) := by
    rw [hc, DihedralGroup.orderOf_r, ZMod.val_natCast]
    have hqk : q ∣ k := dvd_mul_left _ _
    have h1 : 1 < 2 ^ (j-1) := Nat.one_lt_two_pow (by omega)
    have hlt : q < k := by
      show q < 2 ^ (j-1) * q
      exact lt_mul_left hq0 h1
    rw [Nat.mod_eq_of_lt hlt, Nat.gcd_eq_right hqk]
    exact Nat.mul_div_cancel _ hq0
  have hCcard : Nat.card (zpowers c) = 2 ^ (j-1) := by rw [Nat.card_zpowers, hoc]
  set P : ZMod k → Subgroup (DihedralGroup k) := fun i => closure {c, DihedralGroup.sr i} with hP
  -- membership in `P i`
  let S : ZMod k → Subgroup (DihedralGroup k) := fun i =>
    { carrier := {x | x ∈ zpowers c ∨ ∃ y ∈ zpowers c, x = DihedralGroup.sr i * y}
      one_mem' := Or.inl (one_mem _)
      mul_mem' := by
        have tw : ∀ y ∈ zpowers c, DihedralGroup.sr i * y = y⁻¹ * DihedralGroup.sr i := by
          rintro y ⟨m, rfl⟩
          show DihedralGroup.sr i * c ^ m = (c ^ m)⁻¹ * DihedralGroup.sr i
          rw [hc, DihedralGroup.r_zpow, DihedralGroup.inv_r, DihedralGroup.sr_mul_r,
            DihedralGroup.r_mul_sr, sub_neg_eq_add]
        have tw' : ∀ y ∈ zpowers c, y * DihedralGroup.sr i = DihedralGroup.sr i * y⁻¹ := by
          intro y hy
          rw [tw y⁻¹ (inv_mem hy), inv_inv]
        rintro a b (ha | ⟨y, hy, rfl⟩) (hb | ⟨z, hz, rfl⟩)
        · exact Or.inl (mul_mem ha hb)
        · refine Or.inr ⟨a⁻¹ * z, mul_mem (inv_mem ha) hz, ?_⟩
          rw [← mul_assoc, tw' a ha, mul_assoc]
        · exact Or.inr ⟨y * b, mul_mem hy hb, mul_assoc _ _ _⟩
        · refine Or.inl ?_
          have : DihedralGroup.sr i * y * (DihedralGroup.sr i * z) = y⁻¹ * z := by
            rw [tw y hy, mul_assoc, ← mul_assoc (DihedralGroup.sr i),
              DihedralGroup.sr_mul_self, one_mul]
          rw [this]; exact mul_mem (inv_mem hy) hz
      inv_mem' := by
        rintro a (ha | ⟨y, hy, rfl⟩)
        · exact Or.inl (inv_mem ha)
        · refine Or.inr ⟨y, hy, ?_⟩
          have : DihedralGroup.sr i * y * (DihedralGroup.sr i * y) = 1 := by
            obtain ⟨m, rfl⟩ := hy
            show DihedralGroup.sr i * c ^ m * (DihedralGroup.sr i * c ^ m) = 1
            rw [hc, DihedralGroup.r_zpow, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_self]
          exact inv_eq_of_mul_eq_one_right this }
  have hPS : ∀ i, P i = S i := by
    intro i
    apply le_antisymm
    · refine (closure_le _).mpr ?_
      rintro x (rfl | rfl)
      · exact Or.inl (mem_zpowers _)
      · exact Or.inr ⟨1, one_mem _, (mul_one _).symm⟩
    · rintro x (hx | ⟨y, hy, rfl⟩)
      · exact (zpowers_le.mpr (subset_closure (Or.inl rfl) : c ∈ P i)) hx
      · exact mul_mem (subset_closure (Or.inr rfl))
          ((zpowers_le.mpr (subset_closure (Or.inl rfl) : c ∈ P i)) hy)
  have hrot : ∀ y ∈ zpowers c, ∃ m : ℤ, y = DihedralGroup.r ((q : ZMod k) * (m : ZMod k)) := by
    rintro y ⟨m, rfl⟩
    exact ⟨m, by simp only [hc, DihedralGroup.r_zpow]⟩
  have hsrC : ∀ t : ZMod k, DihedralGroup.sr t ∉ zpowers c := by
    intro t ht
    obtain ⟨m, hm⟩ := hrot _ ht
    cases hm
  have hqk : q ∣ k := dvd_mul_left _ _
  let π : ZMod k →+* ZMod q := ZMod.castHom hqk (ZMod q)
  have hπq : π (q : ZMod k) = 0 := by rw [map_natCast, ZMod.natCast_self]
  have hrefl : ∀ i t, DihedralGroup.sr t ∈ P i → π t = π i := by
    intro i t ht
    rw [hPS] at ht
    rcases ht with h | ⟨y, hy, h⟩
    · exact (hsrC t h).elim
    · obtain ⟨m, rfl⟩ := hrot y hy
      rw [DihedralGroup.sr_mul_r] at h
      rw [DihedralGroup.sr.inj h, map_add, map_mul, hπq, zero_mul, add_zero]
  have hPcard : ∀ i, Nat.card (P i) = 2 ^ j := by
    intro i
    have e : (zpowers c) ⊕ (zpowers c) ≃ P i := by
      refine Equiv.ofBijective (Sum.elim
        (fun y => ⟨y.1, by rw [hPS]; exact Or.inl y.2⟩)
        (fun y => ⟨DihedralGroup.sr i * y.1, by rw [hPS]; exact Or.inr ⟨y.1, y.2, rfl⟩⟩)) ⟨?_, ?_⟩
      · have bad : ∀ a b : zpowers c, a.1 ≠ DihedralGroup.sr i * b.1 := by
          intro a b h
          have : DihedralGroup.sr i = a.1 * b.1⁻¹ := by rw [h, mul_inv_cancel_right]
          exact hsrC i (this ▸ mul_mem a.2 (inv_mem b.2))
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Subtype.ext (congrArg (fun z : P i => z.1) h))
        · exact (bad a b (congrArg (fun z : P i => z.1) h)).elim
        · exact (bad b a (congrArg (fun z : P i => z.1) h).symm).elim
        · exact congrArg Sum.inr (Subtype.ext (mul_left_cancel (congrArg (fun z : P i => z.1) h)))
      · rintro ⟨x, hx⟩
        rw [hPS] at hx
        rcases hx with h | ⟨y, hy, h⟩
        · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
        · exact ⟨Sum.inr ⟨y, hy⟩, Subtype.ext h.symm⟩
    rw [← Nat.card_congr e, Nat.card_sum, hCcard, ← h2j]; omega
  have hfac : (Nat.card (DihedralGroup k)).factorization 2 = j := by
    rw [hcard, Nat.factorization_mul (by positivity) hq0.ne', add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hqodd.not_two_dvd_nat, add_zero]
  have hPS' : ∀ i, Nat.card (P i) = 2 ^ (Nat.card (DihedralGroup k)).factorization 2 := by
    intro i; rw [hfac, hPcard]
  let F : Fin q → Sylow 2 (DihedralGroup k) := fun a =>
    Sylow.ofCard (P (a.val : ZMod k)) (hPS' _)
  have hF : Function.Injective F := by
    intro a b h
    have h' : P (a.val : ZMod k) = P (b.val : ZMod k) :=
      congrArg (fun Q : Sylow 2 (DihedralGroup k) => (Q : Subgroup (DihedralGroup k))) h
    have := hrefl (b.val : ZMod k) (a.val : ZMod k) (h' ▸ subset_closure (Or.inr rfl))
    rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt,
      Nat.mod_eq_of_lt b.isLt] at this
    exact Fin.ext this
  have hn : Nat.card (Sylow 2 (DihedralGroup k)) = q := by
    let Q := F ⟨0, hq0⟩
    have hdvd := Q.card_dvd_index
    have hidx : (Q : Subgroup (DihedralGroup k)).index = q := by
      have := (Q : Subgroup (DihedralGroup k)).card_mul_index
      have hQ : Nat.card (Q : Subgroup (DihedralGroup k)) = 2 ^ j := hPcard _
      rw [hQ, hcard] at this
      exact Nat.eq_of_mul_eq_mul_left (by positivity) this
    rw [hidx] at hdvd
    have hle := Nat.card_le_card_of_injective F hF
    rw [Nat.card_fin] at hle
    exact le_antisymm (Nat.le_of_dvd hq0 hdvd) hle
  have hFb : Function.Bijective F := by
    have := Fintype.ofFinite (Sylow 2 (DihedralGroup k))
    refine (Fintype.bijective_iff_injective_and_card F).mpr ⟨hF, ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn]
  refine ⟨hqodd, hcard, hoc, hn, ?_, ?_, ?_⟩
  · rw [hn]
    show (2 ^ j + 1) ≡ 1 [MOD 2 ^ j]
    exact Nat.add_modEq_left
  · intro Q
    obtain ⟨a, rfl⟩ := hFb.2 Q
    exact hPcard _
  · intro A B hAB
    obtain ⟨a, rfl⟩ := hFb.2 A
    obtain ⟨b, rfl⟩ := hFb.2 B
    have hab : a ≠ b := fun h => hAB (by rw [h])
    have key : P (a.val : ZMod k) ⊓ P (b.val : ZMod k) = zpowers c := by
      apply le_antisymm
      · rintro x ⟨hx, hy⟩
        have hx' := hx
        rw [SetLike.mem_coe, hPS] at hx'
        rcases hx' with h | ⟨y, hy', rfl⟩
        · exact h
        · obtain ⟨m, rfl⟩ := hrot y hy'
          exfalso
          rw [DihedralGroup.sr_mul_r] at hx hy
          have h1 := hrefl _ _ hx
          have h2 := hrefl _ _ hy
          have := h1.symm.trans h2
          rw [map_natCast, map_natCast, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt,
            Nat.mod_eq_of_lt b.isLt] at this
          exact hab (Fin.ext this)
      · exact le_inf (zpowers_le.mpr (subset_closure (Or.inl rfl)))
          (zpowers_le.mpr (subset_closure (Or.inl rfl)))
    refine ⟨key, ?_⟩
    show Nat.card (P (a.val : ZMod k) ⊓ P (b.val : ZMod k) : Subgroup (DihedralGroup k)) = _
    rw [key, hCcard]

lemma order_bound {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (S : Sylow p G) :
    Nat.card (S : Subgroup G) * Nat.card (Sylow p G) ≤ Nat.card G := by
  rw [← (S : Subgroup G).card_mul_index]
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.pos_of_ne_zero index_ne_zero_of_finite)
    S.card_dvd_index)

lemma no_smaller {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime] (S : Sylow p G)
    (h1 : 1 < Nat.card (Sylow p G)) (hm : Nat.card (Sylow p G) ≡ 1 [MOD p^2]) :
    p * (p^2+1) ≤ Nat.card G ∧
    (p^2 ∣ Nat.card (S : Subgroup G) → p^2 * (p^2+1) ≤ Nat.card G) := by
  have hn : p^2 + 1 ≤ Nat.card (Sylow p G) := by
    have hd : p^2 ∣ Nat.card (Sylow p G) - 1 := (Nat.modEq_iff_dvd' h1.le).mp hm.symm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hS : p ∣ Nat.card (S : Subgroup G) := by
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp S.isPGroup
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have hb : (S : Subgroup G) = ⊥ := Subgroup.card_eq_one.mp (by simpa using hk)
      have : (S : Subgroup G).Normal := by rw [hb]; infer_instance
      have := Sylow.unique_of_normal S this
      rw [Nat.card_unique] at h1
      omega
    · rw [hk]; exact dvd_pow_self p hk0.ne'
  have key := order_bound S
  constructor
  · exact le_trans (Nat.mul_le_mul (Nat.le_of_dvd Nat.card_pos hS) hn) key
  · intro h
    exact le_trans (Nat.mul_le_mul (Nat.le_of_dvd Nat.card_pos h) hn) key

/-- `grp.sylow.false-converse-of-higher-power-congruence.witness` -/
theorem converseHigherPower :
    (Nat.card (DihedralGroup 5) = 10 ∧ Nat.card (Sylow 2 (DihedralGroup 5)) = 5 ∧ 5 ≡ 1 [MOD 4] ∧
      (∀ P : Sylow 2 (DihedralGroup 5), Nat.card P = 2) ∧
      (∀ P Q : Sylow 2 (DihedralGroup 5), P ≠ Q →
        ((P : Subgroup (DihedralGroup 5)) ⊓ Q).relIndex P = 2)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G),
      Nat.card (S : Subgroup G) * Nat.card (Sylow p G) ≤ Nat.card G) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (S : Sylow p G),
      1 < Nat.card (Sylow p G) → Nat.card (Sylow p G) ≡ 1 [MOD p^2] →
      (p = 2 → 10 ≤ Nat.card G) ∧ (3 ≤ p → 30 ≤ Nat.card G) ∧
      (p^2 ∣ Nat.card (S : Subgroup G) →
        (p = 2 → 20 ≤ Nat.card G) ∧ (3 ≤ p → 90 ≤ Nat.card G))) ∧
    (Nat.card (DihedralGroup 10) = 20 ∧ Nat.card (Sylow 2 (DihedralGroup 10)) = 5 ∧
      (∀ P : Sylow 2 (DihedralGroup 10), Nat.card P = 4) ∧
      (∀ P Q : Sylow 2 (DihedralGroup 10), P ≠ Q →
        (P : Subgroup (DihedralGroup 10)) ⊓ Q = center (DihedralGroup 10) ∧
        Nat.card (center (DihedralGroup 10)) = 2 ∧
        ((P : Subgroup (DihedralGroup 10)) ⊓ Q).relIndex P = 2)) ∧
    (∀ j : ℕ, 2 ≤ j → let q := 2 ^ j + 1
      let k := 2 ^ (j-1) * q
      Odd q ∧ Nat.card (DihedralGroup k) = 2 ^ j * q ∧
      orderOf (DihedralGroup.r (q : ZMod k)) = 2 ^ (j-1) ∧
      Nat.card (Sylow 2 (DihedralGroup k)) = q ∧ 1 < q ∧ q ≡ 1 [MOD 2 ^ j] ∧
      (∀ P : Sylow 2 (DihedralGroup k), Nat.card P = 2 ^ j) ∧
      (∀ P Q : Sylow 2 (DihedralGroup k), P ≠ Q →
        (P : Subgroup (DihedralGroup k)) ⊓ Q = zpowers (DihedralGroup.r (q : ZMod k)) ∧
        ((P : Subgroup (DihedralGroup k)) ⊓ Q).relIndex P = 2)) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      Nat.card (Sylow p G) ≡ 1 [MOD p^2] → 1 < Nat.card (Sylow p G) →
      ∀ P Q : Sylow p G, P ≠ Q → p^2 ≤ ((P : Subgroup G) ⊓ Q).relIndex P ∧
        p^2 ≤ ((P : Subgroup G) ⊓ Q).relIndex Q) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have rel : ∀ {G : Type} [Group G] (A B : Subgroup G) (a b : ℕ), Nat.card (A ⊓ B : Subgroup G) = b →
      Nat.card A = a * b → 0 < b → (A ⊓ B).relIndex A = a := by
    intro G _ A B a b h1 h3 hb
    have := relIndex_mul_relIndex (⊥ : Subgroup G) (A ⊓ B) A bot_le inf_le_left
    rw [relIndex_bot_left, relIndex_bot_left, h1, h3, mul_comm a] at this
    exact Nat.eq_of_mul_eq_mul_left hb this
  -- the family
  have fam : ∀ j : ℕ, 2 ≤ j → let q := 2 ^ j + 1
      let k := 2 ^ (j-1) * q
      Odd q ∧ Nat.card (DihedralGroup k) = 2 ^ j * q ∧
      orderOf (DihedralGroup.r (q : ZMod k)) = 2 ^ (j-1) ∧
      Nat.card (Sylow 2 (DihedralGroup k)) = q ∧ 1 < q ∧ q ≡ 1 [MOD 2 ^ j] ∧
      (∀ P : Sylow 2 (DihedralGroup k), Nat.card P = 2 ^ j) ∧
      (∀ P Q : Sylow 2 (DihedralGroup k), P ≠ Q →
        (P : Subgroup (DihedralGroup k)) ⊓ Q = zpowers (DihedralGroup.r (q : ZMod k)) ∧
        ((P : Subgroup (DihedralGroup k)) ⊓ Q).relIndex P = 2) := by
    intro j hj q k
    obtain ⟨a, b, c, d, e, f, g⟩ := dk_family j hj
    refine ⟨a, b, c, d, Nat.lt_add_of_pos_left (pow_pos two_pos j), by rw [d] at e; exact e, f, fun P Q h => ?_⟩
    obtain ⟨g1, g2⟩ := g P Q h
    refine ⟨g1, rel _ _ 2 (2^(j-1)) g2 ?_ (by positivity)⟩
    have := f P
    rw [this, ← pow_succ']; congr 1; omega
  have f2 := fam 2 (le_refl 2)
  -- `D_5`
  have c5 : Nat.card (DihedralGroup 5) = 10 := by rw [DihedralGroup.nat_card]
  have h5P : ∀ P : Sylow 2 (DihedralGroup 5), Nat.card P = 2 := by
    intro P
    have hf : Nat.factorization 10 2 = 1 := by
      rw [show (10:ℕ) = 2^1 * 5 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
        add_apply, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    have := P.card_eq_multiplicity
    rw [c5, hf] at this
    exact this
  have o5 : ∀ i : ZMod 5, DihedralGroup.sr i * DihedralGroup.sr i = 1 :=
    fun i => DihedralGroup.sr_mul_self i
  have n5 : Nat.card (Sylow 2 (DihedralGroup 5)) = 5 := by
    have hc : ∀ i : ZMod 5, Nat.card (zpowers (DihedralGroup.sr i)) =
        2 ^ (Nat.card (DihedralGroup 5)).factorization 2 := by
      intro i
      obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (DihedralGroup 5)))
      rw [← P.card_eq_multiplicity, h5P, Nat.card_zpowers, DihedralGroup.orderOf_sr]
    let F : ZMod 5 → Sylow 2 (DihedralGroup 5) := fun i => Sylow.ofCard _ (hc i)
    have hF : Function.Injective F := by
      intro a b h
      have h' : zpowers (DihedralGroup.sr a) = zpowers (DihedralGroup.sr b) :=
        congrArg (fun Q : Sylow 2 (DihedralGroup 5) => (Q : Subgroup (DihedralGroup 5))) h
      have : DihedralGroup.sr a ∈ zpowers (DihedralGroup.sr b) := h' ▸ mem_zpowers _
      rcases (mem_zpowers_of_sq (o5 b)).mp this with h | h
      · rw [DihedralGroup.one_def] at h; cases h
      · exact DihedralGroup.sr.inj h
    have hle := Nat.card_le_card_of_injective F hF
    rw [Nat.card_zmod] at hle
    let Q := F 0
    have hdvd := Q.card_dvd_index
    have hidx : (Q : Subgroup (DihedralGroup 5)).index = 5 := by
      have := (Q : Subgroup (DihedralGroup 5)).card_mul_index
      have hQ : Nat.card (Q : Subgroup (DihedralGroup 5)) = 2 := h5P Q
      rw [hQ, c5] at this
      omega
    rw [hidx] at hdvd
    exact le_antisymm (Nat.le_of_dvd (by norm_num) hdvd) hle
  have d5 : ∀ P Q : Sylow 2 (DihedralGroup 5), P ≠ Q →
      ((P : Subgroup (DihedralGroup 5)) ⊓ Q).relIndex P = 2 := by
    intro P Q h
    refine rel _ _ 2 1 ?_ (h5P P) one_pos
    have hd : Nat.card ((P : Subgroup (DihedralGroup 5)) ⊓ Q : Subgroup (DihedralGroup 5)) ∣ 2 :=
      by
        have := card_dvd_of_le (inf_le_left : (P : Subgroup (DihedralGroup 5)) ⊓ Q ≤ P)
        rwa [h5P P] at this
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h1
    · exact h1
    · exfalso
      apply h
      have e1 := eq_of_le_of_card_ge (inf_le_left : (P : Subgroup (DihedralGroup 5)) ⊓ Q ≤ P)
        (by rw [h1]; exact (h5P P).le)
      have e2 := eq_of_le_of_card_ge (inf_le_right : (P : Subgroup (DihedralGroup 5)) ⊓ Q ≤ Q)
        (by rw [h1]; exact (h5P Q).le)
      exact Sylow.ext (e1.symm.trans e2)
  refine ⟨⟨c5, n5, by decide, h5P, d5⟩, fun G _ _ p _ S => order_bound S, ?_, ?_, fam, ?_⟩
  · intro G _ _ p _ S h1 hm
    obtain ⟨a, b⟩ := no_smaller S h1 hm
    have three : 3 ≤ p → 3 * (3^2+1) ≤ p * (p^2+1) := fun h =>
      Nat.mul_le_mul h (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 1)
    have three' : 3 ≤ p → 3^2 * (3^2+1) ≤ p^2 * (p^2+1) := fun h =>
      Nat.mul_le_mul (Nat.pow_le_pow_left h 2) (Nat.add_le_add_right (Nat.pow_le_pow_left h 2) 1)
    refine ⟨?_, fun h => le_trans (three h) a, fun hd => ⟨?_, fun h => le_trans (three' h) (b hd)⟩⟩
    · rintro rfl; exact a
    · rintro rfl; exact b hd
  · obtain ⟨-, c10, -, n10, -, -, hP, hI⟩ := f2
    refine ⟨c10, n10, hP, fun P Q h => ?_⟩
    obtain ⟨i1, i2⟩ := hI P Q h
    have hz : center (DihedralGroup 10) = zpowers (DihedralGroup.r (5 : ZMod 10)) := by
      have o : DihedralGroup.r (5 : ZMod 10) * DihedralGroup.r 5 = 1 := by decide
      ext x
      rw [mem_zpowers_of_sq o, mem_center_iff]
      revert x
      decide
    refine ⟨i1.trans hz.symm, ?_, i2⟩
    rw [hz, Nat.card_zpowers]
    exact orderOf_eq_prime (by decide) (by decide)
  · intro h
    have hlt : 1 < Nat.card (Sylow 2 (DihedralGroup 5)) := by rw [n5]; norm_num
    have := Finite.one_lt_card_iff_nontrivial.mp hlt
    obtain ⟨P, Q, hPQ⟩ := exists_pair_ne (Sylow 2 (DihedralGroup 5))
    have := (h (DihedralGroup 5) 2 (by rw [n5]; decide) hlt P Q hPQ).1
    rw [d5 P Q hPQ] at this
    omega

/-! ### `G_2` and `G_4` -/

def rels (t : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ 7, FreeGroup.of 1 ^ 3,
    FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ t)⁻¹}

abbrev Gt (t : ℕ) := PresentedGroup (rels t)
def ga (t : ℕ) : Gt t := PresentedGroup.of 0
def gb (t : ℕ) : Gt t := PresentedGroup.of 1

lemma ga7 (t : ℕ) : ga t ^ 7 = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels t) (x := FreeGroup.of 0 ^ 7) (Or.inl rfl)
  rwa [map_pow] at this

lemma gb3 (t : ℕ) : gb t ^ 3 = 1 := by
  have := PresentedGroup.one_of_mem (rels := rels t) (x := FreeGroup.of 1 ^ 3) (Or.inr (Or.inl rfl))
  rwa [map_pow] at this

lemma gconj (t : ℕ) : gb t * ga t * (gb t)⁻¹ = ga t ^ t := by
  have := PresentedGroup.one_of_mem (rels := rels t)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ t)⁻¹)
    (Or.inr (Or.inr rfl))
  simp only [map_mul, map_inv, map_pow] at this
  exact mul_inv_eq_one.mp this

lemma gconjpow (t i : ℕ) : gb t * ga t ^ i = ga t ^ (i * t) * gb t := by
  have h : (gb t * ga t * (gb t)⁻¹) ^ i = gb t * ga t ^ i * (gb t)⁻¹ := conj_pow
  rw [gconj, ← pow_mul, Nat.mul_comm] at h
  rw [h, inv_mul_cancel_right]

/-- Every element of `G_t` is `a^i b^j`. -/
lemma normal_form (t : ℕ) (x : Gt t) : ∃ v : Fin 7 × Fin 3, x = ga t ^ v.1.val * gb t ^ v.2.val := by
  let T : Set (Gt t) := {y | ∃ i j : ℕ, y = ga t ^ i * gb t ^ j}
  have ha : ∀ y ∈ T, ga t * y ∈ T := by
    rintro y ⟨i, j, rfl⟩
    exact ⟨i+1, j, by rw [← mul_assoc, ← pow_succ']⟩
  have hb : ∀ y ∈ T, gb t * y ∈ T := by
    rintro y ⟨i, j, rfl⟩
    exact ⟨i * t, j+1, by rw [← mul_assoc, gconjpow, mul_assoc, ← pow_succ']⟩
  have iter : ∀ g : Gt t, (∀ y ∈ T, g * y ∈ T) → ∀ n : ℕ, ∀ y ∈ T, g ^ n * y ∈ T := by
    intro g hg n
    induction n with
    | zero => intro y hy; rwa [pow_zero, one_mul]
    | succ n ih => intro y hy; rw [pow_succ, mul_assoc]; exact ih _ (hg y hy)
  have main : (∀ y ∈ T, x * y ∈ T) ∧ (∀ y ∈ T, x⁻¹ * y ∈ T) := by
    have hx : x ∈ closure (Set.range (PresentedGroup.of (rels := rels t))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hx using closure_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have inv : ∀ (g : Gt t) (n : ℕ), g ^ (n+1) = 1 → g⁻¹ = g ^ n := fun g n h =>
        inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact h)
      fin_cases i
      · refine ⟨ha, fun y hy => ?_⟩
        show (ga t)⁻¹ * y ∈ T
        rw [inv _ 6 (ga7 t)]; exact iter _ ha 6 y hy
      · refine ⟨hb, fun y hy => ?_⟩
        show (gb t)⁻¹ * y ∈ T
        rw [inv _ 2 (gb3 t)]; exact iter _ hb 2 y hy
    | one => simp
    | mul a b _ _ iha ihb =>
      refine ⟨fun y hy => ?_, fun y hy => ?_⟩
      · rw [mul_assoc]; exact iha.1 _ (ihb.1 y hy)
      · rw [mul_inv_rev, mul_assoc]; exact ihb.2 _ (iha.2 y hy)
    | inv a _ ih => exact ⟨ih.2, by simpa only [inv_inv] using ih.1⟩
  obtain ⟨i, j, h⟩ := main.1 1 ⟨0, 0, by simp⟩
  rw [mul_one] at h
  refine ⟨(⟨i % 7, Nat.mod_lt _ (by norm_num)⟩, ⟨j % 3, Nat.mod_lt _ (by norm_num)⟩), ?_⟩
  show x = ga t ^ (i % 7) * gb t ^ (j % 3)
  rw [← pow_eq_pow_mod i (ga7 t), ← pow_eq_pow_mod j (gb3 t), h]

lemma G_card (t : ℕ) (u : (ZMod 7)ˣ) (hu : (u : ZMod 7) = t) (hu3 : u ^ 3 = 1) (hu1 : u ≠ 1) :
    Finite (Gt t) ∧ Nat.card (Gt t) = 21 := by
  have sur : Function.Surjective (fun v : Fin 7 × Fin 3 => ga t ^ v.1.val * gb t ^ v.2.val) :=
    fun x => let ⟨v, hv⟩ := normal_form t x; ⟨v, hv.symm⟩
  have fin : Finite (Gt t) := Finite.of_surjective _ sur
  refine ⟨fin, le_antisymm ?_ ?_⟩
  · simpa using Nat.card_le_card_of_surjective _ sur
  let A : Perm (ZMod 7) := Equiv.addRight 1
  let B : Perm (ZMod 7) := MulAction.toPerm u
  have hA : ∀ n : ℕ, ∀ x, (A ^ n) x = x + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [pow_succ, Perm.mul_apply, ih]
      show x + 1 + (n : ZMod 7) = x + ((n+1 : ℕ) : ZMod 7)
      push_cast; ring
  have hB : ∀ n : ℕ, ∀ x : ZMod 7, (B ^ n) x = ((u ^ n : (ZMod 7)ˣ) : ZMod 7) * x := by
    intro n x
    have e : B ^ n = MulAction.toPerm (u ^ n) :=
      (map_pow (MulAction.toPermHom (ZMod 7)ˣ (ZMod 7)) u n).symm
    rw [e]; rfl
  have A7 : A ^ 7 = 1 := by
    ext x; rw [hA, Perm.one_apply, ZMod.natCast_self, add_zero]
  have B3 : B ^ 3 = 1 := by
    ext x; rw [hB, hu3]; simp
  have rel : B * A * B⁻¹ = A ^ t := by
    rw [mul_inv_eq_iff_eq_mul]
    ext x
    rw [Perm.mul_apply, Perm.mul_apply, hA]
    show (u : ZMod 7) * (x + 1) = (u : ZMod 7) * x + t
    rw [← hu]; ring
  have hf : ∀ r ∈ rels t, FreeGroup.lift ![A, B] r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simpa using A7
    · simpa using B3
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [rel, mul_inv_cancel]
  let φ : Gt t →* Perm (ZMod 7) := PresentedGroup.toGroup hf
  have φa : φ (ga t) = A := by
    show PresentedGroup.toGroup hf (PresentedGroup.of 0) = A
    rw [PresentedGroup.toGroup.of]; rfl
  have φb : φ (gb t) = B := by
    show PresentedGroup.toGroup hf (PresentedGroup.of 1) = B
    rw [PresentedGroup.toGroup.of]; rfl
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have oA : orderOf A = 7 := by
    refine orderOf_eq_prime A7 (fun h => ?_)
    have := congrArg (fun f : Perm (ZMod 7) => f 0) h
    change (0:ZMod 7) + 1 = 0 at this
    rw [zero_add] at this
    exact one_ne_zero this
  have oB : orderOf B = 3 := by
    refine orderOf_eq_prime B3 (fun h => ?_)
    have := congrArg (fun f : Perm (ZMod 7) => f 1) h
    change (u : ZMod 7) * 1 = 1 at this
    rw [mul_one] at this
    exact hu1 (Units.ext this)
  have h7 : 7 ∣ Nat.card (Gt t) := by
    rw [← oA, ← φa]; exact (orderOf_map_dvd φ _).trans (orderOf_dvd_natCard _)
  have h3 : 3 ∣ Nat.card (Gt t) := by
    rw [← oB, ← φb]; exact (orderOf_map_dvd φ _).trans (orderOf_dvd_natCard _)
  exact Nat.le_of_dvd Nat.card_pos (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h7 h3)

/-- `grp.sylow.false-different-t-different-groups.witness` -/
theorem sameGroupG2G4 :
    Nat.card (Gt 2) = 21 ∧ Nat.card (Gt 4) = 21 ∧
    gb 2 ^ 2 * ga 2 * (gb 2 ^ 2)⁻¹ = ga 2 ^ 4 ∧ ga 2 ^ 2 ≠ ga 2 ^ 4 ∧
    (∃ e : Gt 4 ≃* Gt 2, e (ga 4) = ga 2 ∧ e (gb 4) = gb 2 ^ 2) ∧
    ¬ IsEmpty (Gt 2 ≃* Gt 4) := by
  obtain ⟨f2, c2⟩ := G_card 2 (ZMod.unitOfCoprime 2 (by decide)) rfl (by decide) (by decide)
  obtain ⟨f4, c4⟩ := G_card 4 (ZMod.unitOfCoprime 4 (by decide)) rfl (by decide) (by decide)
  have hb2 : gb 2 ^ 2 * ga 2 * (gb 2 ^ 2)⁻¹ = ga 2 ^ 4 := by
    have h : gb 2 ^ 2 * ga 2 = ga 2 ^ 4 * gb 2 ^ 2 := by
      have h1 := gconjpow 2 1
      have h2' := gconjpow 2 2
      rw [pow_one] at h1
      rw [pow_two (gb 2), mul_assoc, h1, ← mul_assoc]
      show gb 2 * ga 2 ^ 2 * gb 2 = _
      rw [h2', mul_assoc]
    rw [h, mul_inv_cancel_right]
  have ane : ga 2 ≠ 1 := by
    intro h
    have gen : ∀ x : Gt 2, x ^ 3 = 1 := by
      intro x
      obtain ⟨v, rfl⟩ := normal_form 2 x
      rw [h, one_pow, one_mul, ← pow_mul, mul_comm, pow_mul, gb3, one_pow]
    have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Gt 2) 7 (by rw [c2]; norm_num)
    have := orderOf_dvd_of_pow_eq_one (gen x)
    rw [hx] at this
    norm_num at this
  have h24 : ga 2 ^ 2 ≠ ga 2 ^ 4 := by
    intro h
    have h2 : ga 2 ^ 2 = 1 := by
      have : ga 2 ^ 2 * 1 = ga 2 ^ 2 * ga 2 ^ 2 := by
        rw [mul_one, ← pow_add]; exact h
      exact (mul_left_cancel this).symm
    apply ane
    have := ga7 2
    rw [show (7:ℕ) = 2*3+1 by norm_num, pow_succ, pow_mul, h2, one_pow, one_mul] at this
    exact this
  have hf : ∀ r ∈ rels 4, FreeGroup.lift ![ga 2, gb 2 ^ 2] r = 1 := by
    rintro r (rfl | rfl | rfl)
    · simpa using ga7 2
    · simp only [map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← pow_mul, mul_comm, pow_mul, gb3, one_pow]
    · simp only [map_mul, map_inv, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hb2, mul_inv_cancel]
  let φ : Gt 4 →* Gt 2 := PresentedGroup.toGroup hf
  have φa : φ (ga 4) = ga 2 := by
    show PresentedGroup.toGroup hf (PresentedGroup.of 0) = _
    rw [PresentedGroup.toGroup.of]; rfl
  have φb : φ (gb 4) = gb 2 ^ 2 := by
    show PresentedGroup.toGroup hf (PresentedGroup.of 1) = _
    rw [PresentedGroup.toGroup.of]; rfl
  have sur : Function.Surjective φ := by
    intro x
    obtain ⟨v, rfl⟩ := normal_form 2 x
    refine ⟨ga 4 ^ v.1.val * (gb 4 ^ 2) ^ v.2.val, ?_⟩
    rw [map_mul, map_pow, map_pow, map_pow, φa, φb, ← pow_mul (gb 2),
      show 2*2 = 3+1 by norm_num, pow_succ, gb3, one_mul]
  have bij : Function.Bijective φ :=
    (Nat.bijective_iff_surjective_and_card φ).mpr ⟨sur, by rw [c2, c4]⟩
  refine ⟨c2, c4, hb2, h24, ⟨MulEquiv.ofBijective φ bij, φa, φb⟩, ?_⟩
  exact fun h => h.false (MulEquiv.ofBijective φ bij).symm

/-! ### Disjoint `p`-cycles in `S_{p^2}` -/

section Cyc
variable (p : ℕ) [hp : Fact p.Prime]

def blockHom : (ZMod p → Multiplicative (ZMod p)) →* Perm (ZMod p × ZMod p) :=
  MonoidHom.mk' (fun f => Equiv.prodShear (Equiv.refl _) fun i => Equiv.addRight (f i).toAdd)
    (fun f g => by
      refine Equiv.ext fun x => Prod.ext rfl ?_
      show x.2 + (f x.1 * g x.1).toAdd = x.2 + (g x.1).toAdd + (f x.1).toAdd
      rw [toAdd_mul]; ring)

lemma blockHom_apply (f : ZMod p → Multiplicative (ZMod p)) (x : ZMod p × ZMod p) :
    blockHom p f x = (x.1, x.2 + (f x.1).toAdd) := rfl

/-- The `i`-th of the `p` disjoint `p`-cycles. -/
def cyc (i : ZMod p) : Perm (ZMod p × ZMod p) :=
  blockHom p (Pi.mulSingle i (Multiplicative.ofAdd 1))

lemma cyc_apply_ne (i : ZMod p) (x : ZMod p × ZMod p) (h : x.1 ≠ i) : cyc p i x = x := by
  rw [cyc, blockHom_apply, Pi.mulSingle_eq_of_ne h, toAdd_one, add_zero]

lemma cyc_apply_eq (i y : ZMod p) : cyc p i (i, y) = (i, y + 1) := by
  rw [cyc, blockHom_apply]
  show (i, y + (Pi.mulSingle (M := fun _ : ZMod p => Multiplicative (ZMod p)) i
    (Multiplicative.ofAdd 1) i).toAdd) = _
  rw [Pi.mulSingle_eq_same, toAdd_ofAdd]

lemma cyc_support (i : ZMod p) :
    (cyc p i).supportFinset = Finset.univ.image (fun y => (i, y)) := by
  have h1 : (1 : ZMod p) ≠ 0 := one_ne_zero
  ext ⟨a, y⟩
  rw [Perm.mem_supportFinset_iff, Finset.mem_image]
  constructor
  · intro h
    refine ⟨y, Finset.mem_univ _, ?_⟩
    by_contra hc
    exact h (cyc_apply_ne p i _ (fun e => hc (by simp at e; rw [e])))
  · rintro ⟨z, -, hz⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hz
    rw [cyc_apply_eq]
    intro h
    exact h1 (by simpa using (Prod.ext_iff.mp h).2)

lemma cyc_isCycle (i : ZMod p) : (cyc p i).IsCycle := by
  have pw : ∀ (n : ℕ) (y : ZMod p), (cyc p i ^ n) (i, y) = (i, y + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro y
      rw [pow_succ, Perm.mul_apply, cyc_apply_eq, ih]
      push_cast; ring_nf
  have h0 : cyc p i (i, 0) ≠ (i, 0) := by
    rw [cyc_apply_eq]; simp
  refine ⟨(i, 0), h0, ?_⟩
  rintro ⟨a, y⟩ h
  have : a = i := by
    by_contra hc
    exact h (cyc_apply_ne p i _ hc)
  subst this
  refine ⟨(y.val : ℤ), ?_⟩
  rw [zpow_natCast, pw, zero_add, ZMod.natCast_zmod_val]

/-- `grp.sylow.false-disjoint-cycles-give-sylow-of-sn.witness` -/
theorem disjointCyclesNotSylow :
    (∀ (p : ℕ) [Fact p.Prime],
      Nat.card (ZMod p × ZMod p) = p^2 ∧
      (∀ i : ZMod p, (cyc p i).IsCycle ∧ (cyc p i).supportFinset.card = p) ∧
      (∀ i j : ZMod p, i ≠ j → (cyc p i).Disjoint (cyc p j)) ∧
      Nat.card (closure (Set.range (cyc p))) = p ^ p ∧
      (Nat.factorial (p^2)).factorization p = p + 1 ∧
      p^(p+1) ∣ Nat.card (Perm (ZMod p × ZMod p)) ∧
      ¬ ∃ P : Sylow p (Perm (ZMod p × ZMod p)),
        (P : Subgroup (Perm (ZMod p × ZMod p))) = closure (Set.range (cyc p))) ∧
    (8 ∣ Nat.factorial 4) ∧
    ¬ (∀ (p : ℕ) [Fact p.Prime] (α : Type) [Fintype α] [DecidableEq α]
        (σ : Fin (Fintype.card α / p) → Perm α),
        (∀ i, (σ i).IsCycle ∧ (σ i).supportFinset.card = p) → Pairwise (fun i j => (σ i).Disjoint (σ j)) →
        ∃ P : Sylow p (Perm α), (P : Subgroup (Perm α)) = closure (Set.range σ)) := by
  have main : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (ZMod p × ZMod p) = p^2 ∧
      (∀ i : ZMod p, (cyc p i).IsCycle ∧ (cyc p i).supportFinset.card = p) ∧
      (∀ i j : ZMod p, i ≠ j → (cyc p i).Disjoint (cyc p j)) ∧
      Nat.card (closure (Set.range (cyc p))) = p ^ p ∧
      (Nat.factorial (p^2)).factorization p = p + 1 ∧
      p^(p+1) ∣ Nat.card (Perm (ZMod p × ZMod p)) ∧
      ¬ ∃ P : Sylow p (Perm (ZMod p × ZMod p)),
        (P : Subgroup (Perm (ZMod p × ZMod p))) = closure (Set.range (cyc p)) := by
    intro p hp
    have p2 := hp.out.two_le
    have hc : Nat.card (ZMod p × ZMod p) = p^2 := by
      rw [Nat.card_prod, Nat.card_zmod, sq]
    have inj : Function.Injective (blockHom p) := by
      intro f g h
      funext i
      have := congrArg (fun e : Perm (ZMod p × ZMod p) => (e (i, 0)).2) h
      simp only [blockHom_apply, zero_add] at this
      exact Multiplicative.toAdd.injective this
    have range : closure (Set.range (cyc p)) = (blockHom p).range := by
      apply le_antisymm
      · exact (closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
      rintro _ ⟨f, rfl⟩
      show f ∈ (closure (Set.range (cyc p))).comap (blockHom p)
      refine Subgroup.pi_mem_of_mulSingle_mem f (fun i => ?_)
      rw [Subgroup.mem_comap]
      have e : (Pi.mulSingle i (f i) : ZMod p → Multiplicative (ZMod p)) =
          (Pi.mulSingle i (Multiplicative.ofAdd 1)) ^ (f i).toAdd.val := by
        rw [← Pi.mulSingle_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
          ofAdd_toAdd]
      rw [e, map_pow]
      exact pow_mem (Subgroup.subset_closure (Set.mem_range_self (f := cyc p) i)) _
    have card : Nat.card (closure (Set.range (cyc p))) = p ^ p := by
      rw [range, ← Nat.card_congr (MonoidHom.ofInjective inj).toEquiv, Nat.card_fun,
        Nat.card_zmod]
      congr 1
      exact Nat.card_zmod p
    have fac : (Nat.factorial (p^2)).factorization p = p + 1 := by
      rw [Nat.factorization_def _ hp.out,
        padicValNat_factorial (b := 3) (Nat.log_lt_of_lt_pow (by positivity)
          (Nat.pow_lt_pow_right p2 (by norm_num))),
        show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by norm_num), pow_one,
        Nat.div_self (by positivity), sq, Nat.mul_div_cancel _ hp.out.pos]
    have cp : Nat.card (Perm (ZMod p × ZMod p)) = Nat.factorial (p^2) := by
      rw [Nat.card_perm, hc]
    refine ⟨hc, fun i => ⟨cyc_isCycle p i, ?_⟩, fun i j h x => ?_, card, fac, ?_, ?_⟩
    · rw [cyc_support, Finset.card_image_of_injective _ (fun a b h => (Prod.ext_iff.mp h).2),
        Finset.card_univ, ZMod.card]
    · by_cases hx : x.1 = i
      · exact Or.inr (cyc_apply_ne p j x (fun e => h (hx.symm.trans e)))
      · exact Or.inl (cyc_apply_ne p i x hx)
    · rw [cp, ← fac]; exact Nat.ordProj_dvd _ _
    · rintro ⟨P, hP⟩
      have := P.card_eq_multiplicity
      rw [hP, card, cp, fac] at this
      have := Nat.pow_right_injective p2 this
      omega
  refine ⟨main, by decide, fun h => ?_⟩
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨-, a, b, -, -, -, c⟩ := main 2
  have e : Fintype.card (ZMod 2 × ZMod 2) / 2 = 2 := by decide
  let v : Fin (Fintype.card (ZMod 2 × ZMod 2) / 2) ≃ ZMod 2 := finCongr e
  have := h 2 (ZMod 2 × ZMod 2) (fun i => cyc 2 (v i)) (fun i => a _)
    (fun i j hij => b _ _ (v.injective.ne hij))
  rw [show (fun i => cyc 2 (v i)) = cyc 2 ∘ v from rfl, v.surjective.range_comp] at this
  exact c this

end Cyc

/-! ### Groups of order `pq` -/

lemma pq_count {G : Type*} [Group G] (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p < q) (h : Nat.card G = p * q) (hc : ¬ ∀ a b : G, a * b = b * a) :
    Nat.card (Sylow p G) = q := by
  have hpos : Nat.card G ≠ 0 := by
    rw [h]; exact (mul_pos hp.out.pos hq.out.pos).ne'
  have : Finite G := Nat.finite_of_card_ne_zero hpos
  have fac : ∀ (r s : ℕ), r.Prime → s.Prime → r ≠ s → (r * s).factorization r = 1 := by
    intro r s hr hs hrs
    rw [Nat.factorization_mul hr.ne_zero hs.ne_zero, add_apply, hr.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (fun d => hrs ((Nat.prime_dvd_prime_iff_eq hr hs).mp d))]
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow q G))
  have cP : Nat.card (P : Subgroup G) = p := by
    rw [P.card_eq_multiplicity, h, fac p q hp.out hq.out hpq.ne, pow_one]
  have cQ : Nat.card (Q : Subgroup G) = q := by
    rw [Q.card_eq_multiplicity, h, mul_comm, fac q p hq.out hp.out hpq.ne', pow_one]
  have iP : (P : Subgroup G).index = q := by
    have := (P : Subgroup G).card_mul_index
    rw [cP, h] at this
    exact Nat.eq_of_mul_eq_mul_left hp.out.pos this
  have iQ : (Q : Subgroup G).index = p := by
    have := (Q : Subgroup G).card_mul_index
    rw [cQ, h, mul_comm p] at this
    exact Nat.eq_of_mul_eq_mul_left hq.out.pos this
  have hd := P.card_dvd_index
  rw [iP] at hd
  rcases (Nat.dvd_prime hq.out).mp hd with h1 | h1
  swap
  · exact h1
  exfalso
  apply hc
  have nP : (P : Subgroup G).Normal := by
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp h1).1
    exact P.normal_of_subsingleton
  have nQ : (Q : Subgroup G).Normal := by
    have m := card_sylow_modEq_one q G
    have d := Q.card_dvd_index
    rw [iQ] at d
    have : Nat.card (Sylow q G) = 1 := by
      rcases (Nat.dvd_prime hp.out).mp d with e | e
      · exact e
      · rw [e, Nat.ModEq, Nat.mod_eq_of_lt hpq, Nat.mod_eq_of_lt hq.out.one_lt] at m
        exact absurd m hp.out.one_lt.ne'
    have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp this).1
    exact Q.normal_of_subsingleton
  have co : Nat.Coprime p q := (Nat.coprime_primes hp.out hq.out).mpr hpq.ne
  have dis : Disjoint (P : Subgroup G) Q := by
    rw [disjoint_iff]
    apply Subgroup.card_eq_one.mp
    have a := card_dvd_of_le (inf_le_left : (P : Subgroup G) ⊓ Q ≤ P)
    have b := card_dvd_of_le (inf_le_right : (P : Subgroup G) ⊓ Q ≤ Q)
    rw [cP] at a
    rw [cQ] at b
    exact Nat.eq_one_of_dvd_coprimes co a b
  have gen : ∀ x : G, ∃ a ∈ (P : Subgroup G), ∃ b ∈ (Q : Subgroup G), x = a * b := by
    have comp : IsComplement' (P : Subgroup G) Q :=
      Subgroup.isComplement'_of_card_mul_and_disjoint (by rw [cP, cQ, h]) dis
    intro x
    obtain ⟨⟨a, b⟩, e⟩ := comp.2 x
    exact ⟨a, a.2, b, b.2, e.symm⟩
  have cm : ∀ a ∈ (P : Subgroup G), ∀ b ∈ (Q : Subgroup G), Commute a b := fun a ha b hb =>
    Subgroup.commute_of_normal_of_disjoint _ _ nP nQ dis a b ha hb
  have : Fact p.Prime := hp
  have cycP := isCyclic_of_prime_card cP
  have cycQ := isCyclic_of_prime_card cQ
  have cP' : ∀ a ∈ (P : Subgroup G), ∀ a' ∈ (P : Subgroup G), Commute a a' := by
    intro a ha a' ha'
    let := IsCyclic.commGroup (α := (P : Subgroup G))
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : (P : Subgroup G)) ⟨a', ha'⟩)
  have cQ' : ∀ a ∈ (Q : Subgroup G), ∀ a' ∈ (Q : Subgroup G), Commute a a' := by
    intro a ha a' ha'
    let := IsCyclic.commGroup (α := (Q : Subgroup G))
    exact congrArg Subtype.val (mul_comm (⟨a, ha⟩ : (Q : Subgroup G)) ⟨a', ha'⟩)
  intro x y
  obtain ⟨a, ha, b, hb, rfl⟩ := gen x
  obtain ⟨c, hc', d, hd', rfl⟩ := gen y
  have h1 : Commute a (c * d) := (cP' a ha c hc').mul_right (cm a ha d hd')
  have h2 : Commute b (c * d) := (cm c hc' b hb).symm.mul_right (cQ' b hb d hd')
  exact (h1.mul_left h2).eq

lemma pq_exists (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] (hd : p ∣ q - 1) :
    ∃ (G : Type) (_ : Group G), Nat.card G = p * q ∧ ¬ ∀ a b : G, a * b = b * a := by
  have cu : Nat.card (ZMod q)ˣ = q - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := (ZMod q)ˣ) p (cu ▸ hd)
  let α : MulAut (Multiplicative (ZMod q)) := AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv (ZMod q) u)
  have hα : ∀ (n : ℕ) (x : ZMod q), (α ^ n) (Multiplicative.ofAdd x) =
      Multiplicative.ofAdd (((u ^ n : (ZMod q)ˣ) : ZMod q) * x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ, MulAut.mul_apply]
      show (α ^ n) (Multiplicative.ofAdd ((u : ZMod q) * x)) = _
      rw [ih, pow_succ, Units.val_mul, mul_assoc]
  have α1 : α ≠ 1 := by
    intro h
    have := hα 1 1
    rw [pow_one, pow_one, h, mul_one] at this
    have e : u = 1 := Units.ext (Multiplicative.ofAdd.injective this).symm
    rw [e, orderOf_one] at hu
    exact hp.out.one_lt.ne hu
  have αp : α ^ p = 1 := by
    refine MulEquiv.ext fun x => ?_
    have := hα p x.toAdd
    rw [← hu, pow_orderOf_eq_one, Units.val_one, one_mul, ofAdd_toAdd, hu] at this
    exact this
  have oα : orderOf α = p := orderOf_eq_prime αp α1
  have cz : Nat.card (zpowers α) = p := by rw [Nat.card_zpowers, oα]
  have cm : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  let e : Multiplicative (ZMod p) ≃* zpowers α := mulEquivOfPrimeCardEq cm cz
  let φ : Multiplicative (ZMod p) →* MulAut (Multiplicative (ZMod q)) :=
    (zpowers α).subtype.comp e.toMonoidHom
  refine ⟨Multiplicative (ZMod q) ⋊[φ] Multiplicative (ZMod p), inferInstance, ?_, ?_⟩
  · rw [SemidirectProduct.card, cm, mul_comm p]
    congr 1
    exact Nat.card_zmod q
  · intro h
    apply α1
    obtain ⟨y, hy⟩ := e.surjective ⟨α, mem_zpowers α⟩
    have φy : φ y = α := congrArg Subtype.val hy
    refine MulEquiv.ext fun x => ?_
    have := congrArg SemidirectProduct.left (h (SemidirectProduct.inr y) (SemidirectProduct.inl x))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inr, SemidirectProduct.right_inr,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, one_mul, map_one, mul_one,
      φy] at this
    exact this

/-- `grp.sylow.false-divisibility-forces-non-abelian.witness` -/
theorem cSix :
    (Nat.card (Multiplicative (ZMod 6)) = 6 ∧ 2 ∣ 3 - 1 ∧
      (∀ a b : Multiplicative (ZMod 6), a * b = b * a) ∧
      ∃! H : Subgroup (Multiplicative (ZMod 6)), Nat.card H = 2) ∧
    (∀ (G : Type*) [Group G] (p q : ℕ), p.Prime → q.Prime → p ≠ q → Nat.card G = p * q →
      6 ≤ Nat.card G) ∧
    (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p < q → p ∣ q - 1 →
      Nat.card (Sylow p (Multiplicative (ZMod (p * q)))) = 1 ∧
      (∃ (G : Type) (_ : Group G), Nat.card G = p * q ∧ (¬ ∀ a b : G, a * b = b * a) ∧
        Nat.card (Sylow p G) = q) ∧
      (∀ (G : Type*) [Group G], Nat.card G = p * q → (¬ ∀ a b : G, a * b = b * a) →
        Nat.card (Sylow p G) = q)) ∧
    ¬ (∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p < q → p ∣ q - 1 →
      ∀ (G : Type) [Group G], Nat.card G = p * q →
        Nat.card (Sylow p G) = q ∧ ¬ ∀ a b : G, a * b = b * a) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have one : ∀ (p n : ℕ) [Fact p.Prime] [NeZero n], Nat.card (Sylow p (Multiplicative (ZMod n))) = 1 := by
    intro p n _ _
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p (Multiplicative (ZMod n))))
    have : (P : Subgroup (Multiplicative (ZMod n))).Normal := inferInstance
    have := Sylow.unique_of_normal P this
    exact Nat.card_unique
  have c6 : Nat.card (Multiplicative (ZMod 6)) = 6 := Nat.card_zmod 6
  have f6 : Nat.factorization 6 2 = 1 := by
    rw [show (6:ℕ) = 2 * 3 by norm_num, Nat.factorization_mul (by norm_num) (by norm_num),
      add_apply, Nat.prime_two.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
  have uniq : ∃! H : Subgroup (Multiplicative (ZMod 6)), Nat.card H = 2 := by
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 (Multiplicative (ZMod 6))))
    have cP : Nat.card (P : Subgroup (Multiplicative (ZMod 6))) = 2 := by
      rw [P.card_eq_multiplicity, c6, f6, pow_one]
    refine ⟨P, cP, fun H hH => ?_⟩
    have hH' : Nat.card H = 2 ^ (Nat.card (Multiplicative (ZMod 6))).factorization 2 := by
      rw [c6, f6, pow_one, hH]
    have : Subsingleton (Sylow 2 (Multiplicative (ZMod 6))) :=
      (Nat.card_eq_one_iff_unique.mp (one 2 6)).1
    exact congrArg (fun Q : Sylow 2 (Multiplicative (ZMod 6)) =>
      (Q : Subgroup (Multiplicative (ZMod 6)))) (Subsingleton.elim (Sylow.ofCard H hH') P)
  refine ⟨⟨c6, by decide, fun a b => mul_comm a b, uniq⟩, ?_, ?_, ?_⟩
  · intro G _ p q hp hq hne h
    rw [h]
    have p2 := hp.two_le
    have q2 := hq.two_le
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact Nat.mul_le_mul p2 (show 3 ≤ q by omega)
    · exact Nat.mul_le_mul (show 3 ≤ p by omega) q2
  · intro p q hp hq hpq hd
    have : NeZero (p * q) := ⟨(mul_pos hp.out.pos hq.out.pos).ne'⟩
    refine ⟨one p (p*q), ?_, fun G _ hG hc => pq_count p q hpq hG hc⟩
    obtain ⟨G, iG, cG, nc⟩ := pq_exists p q hd
    exact ⟨G, iG, cG, nc, pq_count p q hpq cG nc⟩
  · intro h
    have := (h 2 3 (by norm_num) (by decide) (Multiplicative (ZMod 6)) c6).2
    exact this (fun a b => mul_comm a b)

/-! ### No element of order `p^n` -/

lemma le_one_element {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : (Nat.card G).factorization p ≤ 1) :
    ∃ g : G, orderOf g = p ^ (Nat.card G).factorization p := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · exact ⟨1, by rw [h0, pow_zero, orderOf_one]⟩
  · rw [h1, pow_one]
    exact exists_prime_orderOf_dvd_card' p (Nat.dvd_of_factorization_pos (by omega))

/-- `grp.sylow.false-element-of-full-p-power-order.witness` -/
theorem fourGroup :
    let V := Multiplicative (ZMod 2 × ZMod 2)
    (Nat.card V = 2^2 ∧ (∀ x : V, x ≠ 1 → orderOf x = 2) ∧ (¬ ∃ x : V, orderOf x = 4) ∧
      ¬ IsCyclic V ∧
      (∃ N : Subgroup V, N ≤ center V ∧ Nat.card N = 2 ∧ ∃ _ : N.Normal, IsCyclic (V ⧸ N) ∧
        Nat.card (V ⧸ N) = 2)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 4 → ∀ (p : ℕ) [Fact p.Prime],
      ∃ g : G, orderOf g = p ^ (Nat.card G).factorization p) ∧
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧
      (∀ x : alternatingGroup (Fin 4), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3) ∧
      (¬ ∃ x : alternatingGroup (Fin 4), orderOf x = 4) ∧
      ∀ p : ℕ, p.Prime → ¬ IsPGroup p (alternatingGroup (Fin 4))) ∧
    (∀ (G : Type*) [Group G] [Finite G], Nat.card G < 12 →
      (∀ r k : ℕ, r.Prime → Nat.card G ≠ r ^ k) → ∀ (p : ℕ) [Fact p.Prime],
      ∃ g : G, orderOf g = p ^ (Nat.card G).factorization p) ∧
    (Nat.card (DihedralGroup 6) = 12 ∧ ¬ ∃ x : DihedralGroup 6, orderOf x = 4) ∧
    (∀ (G : Type*) [Group G] [Finite G] (p n : ℕ) [Fact p.Prime], n ≤ 1 → Nat.card G = p ^ n →
      IsCyclic G) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime],
      ∃ g : G, orderOf g = p ^ (Nat.card G).factorization p) := by
  intro V
  have cV : Nat.card V = 2^2 := by
    show Nat.card (ZMod 2 × ZMod 2) = _
    rw [Nat.card_prod, Nat.card_zmod, sq]
  have sqV : ∀ x : Multiplicative (ZMod 2 × ZMod 2), x^2 = 1 := by decide
  have oV : ∀ x : V, x ≠ 1 → orderOf x = 2 := fun x hx => orderOf_eq_prime (sqV x) hx
  have no4 : ¬ ∃ x : V, orderOf x = 4 := by
    rintro ⟨x, hx⟩
    have := Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (sqV x))
    omega
  have fV : (Nat.card V).factorization 2 = 2 := by
    rw [cV, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have no12 : ∀ p : ℕ, p.Prime → ∀ k : ℕ, (12:ℕ) ≠ p ^ k := by
    intro p hp k h
    have d2 : 2 ∣ p ^ k := h ▸ by norm_num
    have d3 : 3 ∣ p ^ k := h ▸ by norm_num
    have a := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow d2)
    have b := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.prime_three.dvd_of_dvd_pow d3)
    omega
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have oA : ∀ x : alternatingGroup (Fin 4), orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 := by
    have k : ∀ x : alternatingGroup (Fin 4), x^2 = 1 ∨ x^3 = 1 := by decide
    intro x
    rcases k x with h | h
    · rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one h) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rcases (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
  refine ⟨⟨cV, oV, no4, ?_, ?_⟩, ?_, ⟨cA, oA, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro h
    have := h.exists_ofOrder_eq_natCard
    obtain ⟨g, hg⟩ := this
    exact no4 ⟨g, by rw [hg, cV]; norm_num⟩
  · let a : V := Multiplicative.ofAdd (1, 0)
    have ha : orderOf a = 2 := oV a (show (Multiplicative.ofAdd (1, 0) : Multiplicative (ZMod 2 × ZMod 2)) ≠ 1 by decide)
    have cN : Nat.card (zpowers a) = 2 := by rw [Nat.card_zpowers, ha]
    have nN : (zpowers a).Normal := inferInstance
    have cQ : Nat.card (V ⧸ zpowers a) = 2 := by
      have := (zpowers a).card_eq_card_quotient_mul_card_subgroup
      rw [cV, cN] at this
      omega
    refine ⟨zpowers a, ?_, cN, nN, isCyclic_of_prime_card cQ, cQ⟩
    intro x _
    exact mem_center_iff.mpr (fun y => mul_comm y x)
  · intro G _ _ hG p hp
    apply le_one_element p
    by_contra h
    have d : p ^ 2 ∣ Nat.card G :=
      (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr (by omega)
    have := Nat.le_of_dvd Nat.card_pos d
    have := Nat.pow_le_pow_left hp.out.two_le 2
    omega
  · rintro ⟨x, hx⟩
    rcases oA x with h | h | h <;> omega
  · intro p hp h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp h
    exact no12 p hp k (cA.symm.trans hk)
  · intro G _ _ hG hnp p hp
    apply le_one_element p
    by_contra h
    have d : p ^ 2 ∣ Nat.card G :=
      (hp.out.pow_dvd_iff_le_factorization Nat.card_pos.ne').mpr (by omega)
    have l := Nat.le_of_dvd Nat.card_pos d
    have p3 : p ≤ 3 := by
      by_contra c
      have := Nat.pow_le_pow_left (show 4 ≤ p by omega) 2
      omega
    have p2 := hp.out.two_le
    have pos : 0 < Nat.card G := Nat.card_pos
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl
    · have : Nat.card G = 4 ∨ Nat.card G = 8 := by omega
      rcases this with e | e
      · exact hnp 2 2 Nat.prime_two e
      · exact hnp 2 3 Nat.prime_two e
    · have : Nat.card G = 9 := by omega
      exact hnp 3 2 Nat.prime_three this
  · refine ⟨DihedralGroup.nat_card, ?_⟩
    rintro ⟨x, hx⟩
    have k : ∀ x : DihedralGroup 6, x^6 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (k x)
    rw [hx] at this
    omega
  · intro G _ _ p n hp hn h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · have : Subsingleton G := (Nat.card_eq_one_iff_unique.mp (by simpa using h)).1
      infer_instance
    · exact isCyclic_of_prime_card (p := p) (by simpa using h)
  · intro h
    have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := h V 2
    rw [fV] at hg
    exact no4 ⟨g, hg⟩

/-! ### Even order without a subgroup of index two -/

lemma a4_no_index_two (H : Subgroup (alternatingGroup (Fin 4))) : H.index ≠ 2 := by
  intro h
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have cH : Nat.card H = 6 := by
    have := H.card_mul_index
    rw [h, cA] at this
    omega
  have key : ∀ x : alternatingGroup (Fin 4), x^3 = 1 → x ∈ H := by
    intro x hx
    have e : x = (x^2)^2 := by
      rw [← pow_mul, show 2*2 = 3+1 by norm_num, pow_succ, hx, one_mul]
    rw [e]
    exact Subgroup.sq_mem_of_index_two h _
  have nine : Nat.card {x : alternatingGroup (Fin 4) // x^3 = 1} = 9 := by
    rw [Nat.card_eq_fintype_card]; decide
  have := Nat.card_le_card_of_injective
    (fun x : {x : alternatingGroup (Fin 4) // x^3 = 1} => (⟨x.1, key x.1 x.2⟩ : H))
    (fun a b e => Subtype.ext (congrArg (fun z : H => z.1) e))
  omega

lemma small_even {G : Type*} [Group G] [Finite G] (he : Even (Nat.card G)) (h : Nat.card G < 12) :
    ∃ H : Subgroup G, H.index = 2 := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have pos : 0 < Nat.card G := Nat.card_pos
  have mk : ∀ m : ℕ, Nat.card G = m * 2 → ∀ H : Subgroup G, Nat.card H = m → H.index = 2 := by
    intro m hm H hH
    have := H.card_mul_index
    rw [hH, hm] at this
    exact Nat.eq_of_mul_eq_mul_left (by rw [hm] at pos; omega) this
  have pw : ∀ k : ℕ, Nat.card G = 2^k * 2 → ∃ H : Subgroup G, H.index = 2 := by
    intro k hk
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 2 (n := k) ⟨2, hk⟩
    exact ⟨H, mk _ hk H hH⟩
  have od : ∀ m : ℕ, m.Prime → Nat.card G = m * 2 → ∃ H : Subgroup G, H.index = 2 := by
    intro m hm hk
    have : Fact m.Prime := ⟨hm⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) m ⟨2, hk⟩
    exact ⟨zpowers g, mk m hk _ (by rw [Nat.card_zpowers, hg])⟩
  obtain ⟨r, hr⟩ := he
  have : Nat.card G = 2 ∨ Nat.card G = 4 ∨ Nat.card G = 6 ∨ Nat.card G = 8 ∨ Nat.card G = 10 := by
    omega
  rcases this with e | e | e | e | e
  · exact pw 0 (by rw [e]; rfl)
  · exact pw 1 (by rw [e]; rfl)
  · exact od 3 Nat.prime_three e
  · exact pw 2 (by rw [e]; rfl)
  · exact od 5 (by norm_num) e

/-- `grp.sylow.false-even-order-index-two.witness` -/
theorem evenOrderNoIndexTwo :
    (Nat.card (alternatingGroup (Fin 4)) = 12 ∧ Even 12 ∧
      (∀ H : Subgroup (alternatingGroup (Fin 4)), Nat.card H ≠ 6) ∧
      (∀ H : Subgroup (alternatingGroup (Fin 4)), H.index ≠ 2)) ∧
    (∀ (G : Type*) [Group G] [Finite G], Even (Nat.card G) → Nat.card G < 12 →
      ∃ H : Subgroup G, H.index = 2) ∧
    (let t : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
     ∃ ht : t ∈ alternatingGroup (Fin 4),
      let s : alternatingGroup (Fin 4) := ⟨t, ht⟩
      (∀ x, s * (s * x) = x) ∧ (∀ x, s * x ≠ x) ∧
      Perm.sign (Equiv.mulLeft s) = 1) ∧
    (∀ g : alternatingGroup (Fin 4), Perm.sign (Equiv.mulLeft g) = 1) ∧
    ¬ (∀ (G : Type) [Group G] [Finite G], Even (Nat.card G) → ∃ H : Subgroup G, H.index = 2) := by
  have cA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [Nat.card_eq_fintype_card]; decide
  have ev : ∀ g : alternatingGroup (Fin 4), Perm.sign (Equiv.mulLeft g) = 1 := by
    let f : alternatingGroup (Fin 4) →* ℤˣ :=
      Perm.sign.comp (MulAction.toPermHom (alternatingGroup (Fin 4)) (alternatingGroup (Fin 4)))
    have hf : f = 1 := by
      by_contra h
      apply a4_no_index_two f.ker
      rw [Subgroup.index_ker]
      have hne : f.range ≠ ⊥ := fun hb => h (MonoidHom.range_eq_bot_iff.mp hb)
      have d : Nat.card f.range ∣ 2 := by
        have := f.range.card_subgroup_dvd_card
        rwa [show Nat.card ℤˣ = 2 by rw [Nat.card_eq_fintype_card]; rfl] at this
      rcases (Nat.dvd_prime Nat.prime_two).mp d with e | e
      · exact (hne (Subgroup.card_eq_one.mp e)).elim
      · exact e
    intro g
    exact DFunLike.congr_fun hf g
  refine ⟨⟨cA, by decide, fun H hH => ?_, a4_no_index_two⟩,
    fun G _ _ he h => small_even he h, ?_, ev, ?_⟩
  · apply a4_no_index_two H
    have := H.card_mul_index
    rw [hH, cA] at this
    omega
  · intro t
    have ht : t ∈ alternatingGroup (Fin 4) := by
      rw [Perm.mem_alternatingGroup]; decide
    refine ⟨ht, ?_⟩
    intro s
    refine ⟨fun x => ?_, fun x h => ?_, ev s⟩
    · have : s * s = 1 := Subtype.ext (show t * t = 1 by decide)
      rw [← mul_assoc, this, one_mul]
    · have : s = 1 := mul_right_cancel (h.trans (one_mul x).symm)
      exact absurd (congrArg Subtype.val this) (show t ≠ 1 by decide)
  · intro h
    obtain ⟨H, hH⟩ := h (alternatingGroup (Fin 4)) (by rw [cA]; decide)
    exact a4_no_index_two H hH

end Arche.Lessons.Sol.L5.B25
