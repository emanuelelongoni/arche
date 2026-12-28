import Mathlib

/-!
Worked solutions on Sylow subgroups: concrete groups (16-18) and first exercises (01-07).
-/

namespace Arche.Lessons.Sol.L5.C14

open Equiv Subgroup
open scoped Pointwise

/-! ### Sylow 2-subgroups of symmetric groups are self-normalising -/

/-- An element of 2-power order that normalises a Sylow 2-subgroup lies in it. -/
theorem mem_of_two_element {G : Type*} [Group G] (P : Sylow 2 G) (g : G)
    (hn : g ∈ normalizer ((P : Subgroup G) : Set G)) (a : ℕ) (ha : g ^ (2 ^ a) = 1) :
    g ∈ (P : Subgroup G) := by
  have h1 : IsPGroup 2 (zpowers g) := by
    rintro ⟨x, hx⟩
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hx
    refine ⟨a, Subtype.ext ?_⟩
    show (g ^ k) ^ (2 ^ a) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ha, one_zpow]
  have h2 := IsPGroup.to_sup_of_normal_right' h1 P.isPGroup (zpowers_le.2 hn)
  have h3 := (P.maximal_isPGroup.eq_of_le h2 le_sup_right).symm
  rw [← h3]
  exact Subgroup.mem_sup_left (mem_zpowers g)

theorem eq_one_of_odd {G : Type*} [Group G] (g : G) (h : Odd (orderOf g)) (h2 : g ^ 2 = 1) :
    g = 1 := by
  have : orderOf g ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime Nat.prime_two).1 this with h1 | h1
  · exact orderOf_eq_one_iff.1 h1
  · rw [h1] at h; exact absurd h (by decide)

section
variable {α : Type} [Fintype α] [DecidableEq α] (P : Sylow 2 (Perm α))

/-- The points of the orbit of `x` under `P`. -/
def Orb (x y : α) : Prop := ∃ h ∈ (P : Subgroup (Perm α)), h x = y

theorem orb_refl (x : α) : Orb P x x := ⟨1, one_mem _, rfl⟩

theorem orb_symm {x y : α} (h : Orb P x y) : Orb P y x := by
  obtain ⟨h, hh, rfl⟩ := h
  exact ⟨h⁻¹, inv_mem hh, by simp⟩

theorem orb_trans {x y z : α} (h : Orb P x y) (k : Orb P y z) : Orb P x z := by
  obtain ⟨h, hh, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := k
  exact ⟨k * h, mul_mem hk hh, rfl⟩

theorem orb_act {h : Perm α} (hh : h ∈ (P : Subgroup (Perm α))) (x y : α) :
    Orb P x (h y) ↔ Orb P x y :=
  ⟨fun k => orb_trans P k (orb_symm P ⟨h, hh, rfl⟩), fun k => orb_trans P k ⟨h, hh, rfl⟩⟩

/-- The action of an element of `P` on an orbit. -/
def res (x : α) : (P : Subgroup (Perm α)) →* Perm {y // Orb P x y} where
  toFun h := (h : Perm α).subtypePerm (fun y => orb_act P h.2 x y)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The image of `P` on each of its orbits is a Sylow subgroup of the symmetric group. -/
theorem res_max (x0 : α) (Q : Subgroup (Perm {y // Orb P x0 y})) (hQ : IsPGroup 2 Q)
    (hle : (res P x0).range ≤ Q) : Q = (res P x0).range := by
  classical
  refine le_antisymm ?_ hle
  intro q hq
  let K : Subgroup (Perm α) :=
    { carrier := {σ | (∃ q ∈ Q, ∀ y : {y // Orb P x0 y}, σ y = (q y : α)) ∧
        ∀ x, ¬ Orb P x0 x → ∃ h ∈ (P : Subgroup (Perm α)), ∀ y, Orb P x y → σ y = h y}
      one_mem' := ⟨⟨1, one_mem _, fun _ => rfl⟩, fun _ _ => ⟨1, one_mem _, fun _ _ => rfl⟩⟩
      mul_mem' := by
        rintro σ τ ⟨⟨a, ha, h1⟩, h2⟩ ⟨⟨b, hb, k1⟩, k2⟩
        refine ⟨⟨a * b, mul_mem ha hb, fun y => ?_⟩, fun x hx => ?_⟩
        · simp only [Perm.mul_apply, k1, h1]
        · obtain ⟨h, hh, e1⟩ := h2 x hx
          obtain ⟨k, hk, e2⟩ := k2 x hx
          refine ⟨h * k, mul_mem hh hk, fun y hy => ?_⟩
          simp only [Perm.mul_apply]
          rw [e2 y hy, e1 _ ((orb_act P hk x y).2 hy)]
      inv_mem' := by
        rintro σ ⟨⟨a, ha, h1⟩, h2⟩
        refine ⟨⟨a⁻¹, inv_mem ha, fun y => ?_⟩, fun x hx => ?_⟩
        · apply σ.injective
          rw [h1]; simp
        · obtain ⟨h, hh, e1⟩ := h2 x hx
          refine ⟨h⁻¹, inv_mem hh, fun y hy => ?_⟩
          apply σ.injective
          rw [e1 _ ((orb_act P (inv_mem hh) x y).2 hy)]
          simp }
  have hK : IsPGroup 2 K := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hQ
    rintro ⟨σ, ⟨a, ha, h1⟩, h2⟩
    refine ⟨n + m, Subtype.ext (Equiv.ext fun y => ?_)⟩
    show (σ ^ (2 ^ (n + m))) y = y
    by_cases hy : Orb P x0 y
    · have key : ∀ k, ∀ z : {y // Orb P x0 y}, (σ ^ k) z = ((a ^ k) z : α) := by
        intro k
        induction k with
        | zero => intro z; rfl
        | succ k ih =>
          intro z
          rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, h1, ih]
      have ha1 : a ^ (2 ^ m) = 1 := by
        have : (⟨a, ha⟩ : Q) ^ (2 ^ m) = 1 := by rw [← hm]; exact pow_card_eq_one'
        exact congrArg Subtype.val this
      have := key (2 ^ (n + m)) ⟨y, hy⟩
      rw [pow_add, mul_comm, pow_mul a, ha1, one_pow] at this
      rw [pow_add, mul_comm]
      exact this
    · obtain ⟨h, hh, e1⟩ := h2 y hy
      have key : ∀ k, (σ ^ k) y = (h ^ k) y ∧ Orb P y ((h ^ k) y) := by
        intro k
        induction k with
        | zero => exact ⟨rfl, orb_refl P y⟩
        | succ k ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
          exact ⟨e1 _ ih.2, (orb_act P hh _ _).2 ih.2⟩
      have hh1 : h ^ (2 ^ n) = 1 := by
        have : (⟨h, hh⟩ : (P : Subgroup (Perm α))) ^ (2 ^ n) = 1 := by
          rw [← hn]; exact pow_card_eq_one'
        exact congrArg Subtype.val this
      rw [(key _).1, pow_add, pow_mul, hh1, one_pow]; rfl
  have hPK : (P : Subgroup (Perm α)) ≤ K := by
    intro h hh
    exact ⟨⟨res P x0 ⟨h, hh⟩, hle ⟨_, rfl⟩, fun _ => rfl⟩, fun _ _ => ⟨h, hh, fun _ _ => rfl⟩⟩
  have hKP := (P.maximal_isPGroup.eq_of_le hK hPK).symm
  have hmem : Perm.ofSubtype q ∈ K :=
    ⟨⟨q, hq, fun y => Perm.ofSubtype_apply_coe q y⟩,
      fun x hx => ⟨1, one_mem _, fun y hy => by
        rw [Perm.ofSubtype_apply_of_not_mem]
        · rfl
        · intro h
          exact hx (orb_trans P h (orb_symm P hy))⟩⟩
  rw [hKP] at hmem
  refine ⟨⟨_, hmem⟩, ?_⟩
  ext y
  exact Perm.ofSubtype_apply_coe q y

def resSylow (x0 : α) : Sylow 2 (Perm {y // Orb P x0 y}) where
  toSubgroup := (res P x0).range
  maximal_isPGroup := ⟨P.isPGroup.of_surjective _ (res P x0).rangeRestrict_surjective,
    fun Q hQ hle => (res_max P x0 Q hQ hle).le⟩

/-- A permutation that agrees on every orbit of `P` with an element of `P` lies in `P`. -/
theorem mem_of_local (σ : Perm α)
    (h : ∀ x, ∃ h ∈ (P : Subgroup (Perm α)), ∀ y, Orb P x y → σ y = h y) :
    σ ∈ (P : Subgroup (Perm α)) := by
  let H : Subgroup (Perm α) :=
    { carrier := {σ | ∀ x, ∃ h ∈ (P : Subgroup (Perm α)), ∀ y, Orb P x y → σ y = h y}
      one_mem' := fun _ => ⟨1, one_mem _, fun _ _ => rfl⟩
      mul_mem' := by
        intro σ τ h2 k2 x
        obtain ⟨h, hh, e1⟩ := h2 x
        obtain ⟨k, hk, e2⟩ := k2 x
        refine ⟨h * k, mul_mem hh hk, fun y hy => ?_⟩
        simp only [Perm.mul_apply]
        rw [e2 y hy, e1 _ ((orb_act P hk x y).2 hy)]
      inv_mem' := by
        intro σ h2 x
        obtain ⟨h, hh, e1⟩ := h2 x
        refine ⟨h⁻¹, inv_mem hh, fun y hy => ?_⟩
        apply σ.injective
        rw [e1 _ ((orb_act P (inv_mem hh) x y).2 hy)]
        simp }
  have hH : IsPGroup 2 H := by
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 P.isPGroup
    rintro ⟨σ, h2⟩
    refine ⟨n, Subtype.ext (Equiv.ext fun y => ?_)⟩
    show (σ ^ (2 ^ n)) y = y
    obtain ⟨h, hh, e1⟩ := h2 y
    have key : ∀ k, (σ ^ k) y = (h ^ k) y ∧ Orb P y ((h ^ k) y) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, orb_refl P y⟩
      | succ k ih =>
        rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih.1]
        exact ⟨e1 _ ih.2, (orb_act P hh _ _).2 ih.2⟩
    have hh1 : h ^ (2 ^ n) = 1 := by
      have : (⟨h, hh⟩ : (P : Subgroup (Perm α))) ^ (2 ^ n) = 1 := by
        rw [← hn]; exact pow_card_eq_one'
      exact congrArg Subtype.val this
    rw [(key _).1, hh1]; rfl
  have hPH : (P : Subgroup (Perm α)) ≤ H := fun g hg _ => ⟨g, hg, fun _ _ => rfl⟩
  rw [P.maximal_isPGroup.eq_of_le hH hPH]
  exact h

/-- Two different orbits of a Sylow 2-subgroup of a symmetric group have different sizes. -/
theorem orb_of_card (x0 x1 : α)
    (hc : Nat.card {y // Orb P x0 y} = Nat.card {y // Orb P x1 y}) : Orb P x0 x1 := by
  classical
  by_contra hne
  have hdisj : ∀ y, Orb P x0 y → ¬ Orb P x1 y := fun y h0 h1 =>
    hne (orb_trans P h0 (orb_symm P h1))
  have e0 : {y // Orb P x0 y} ≃ {y // Orb P x1 y} :=
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hc)
  let Q : Sylow 2 (Perm {y // Orb P x0 y}) :=
    (resSylow P x1).mapSurjective (f := (e0.symm.permCongrHom).toMonoidHom)
      e0.symm.permCongrHom.surjective
  obtain ⟨c, hc'⟩ := MulAction.exists_smul_eq (Perm {y // Orb P x0 y}) (resSylow P x0) Q
  set φ : {y // Orb P x0 y} ≃ {y // Orb P x1 y} := c.trans e0 with hφ
  have conj1 : ∀ h : (P : Subgroup (Perm α)), ∃ k : (P : Subgroup (Perm α)),
      ∀ a, φ (res P x0 k a) = res P x1 h (φ a) := by
    intro h
    have hm : e0.symm.permCongrHom (res P x1 h) ∈ (c • resSylow P x0 : Sylow 2 _) := by
      rw [hc']
      exact Subgroup.mem_map_of_mem _ ⟨h, rfl⟩
    have hm' : e0.symm.permCongrHom (res P x1 h) ∈
        MulAut.conj c • (resSylow P x0 : Subgroup (Perm {y // Orb P x0 y})) := hm
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hm'
    obtain ⟨k, hk⟩ := hm'
    refine ⟨k, fun a => ?_⟩
    have := Equiv.congr_fun hk a
    simp only [MulAut.smul_def, MulAut.conj_inv_apply, Perm.mul_apply] at this
    rw [this]
    simp [φ, Equiv.permCongrHom, Equiv.permCongr_apply]
  have conj2 : ∀ h : (P : Subgroup (Perm α)), ∃ k : (P : Subgroup (Perm α)),
      ∀ b, φ.symm (res P x1 k b) = res P x0 h (φ.symm b) := by
    intro h
    have hm : c * res P x0 h * c⁻¹ ∈ (c • resSylow P x0 : Sylow 2 _) := by
      show MulAut.conj c (res P x0 h) ∈ MulAut.conj c • (resSylow P x0 : Subgroup _)
      exact Subgroup.smul_mem_pointwise_smul _ _ _ ⟨h, rfl⟩
    rw [hc'] at hm
    obtain ⟨y, ⟨k, rfl⟩, hy⟩ := hm
    refine ⟨k, fun b => ?_⟩
    have := Equiv.congr_fun hy (e0.symm b)
    simp [Equiv.permCongrHom, Equiv.permCongr_apply] at this
    apply φ.injective
    rw [Equiv.apply_symm_apply]
    apply e0.symm.injective
    rw [this]
    simp [φ]
  let f : α → α := fun y =>
    if h : Orb P x0 y then (φ ⟨y, h⟩ : α)
    else if h' : Orb P x1 y then (φ.symm ⟨y, h'⟩ : α) else y
  have f0 : ∀ a : {y // Orb P x0 y}, f a = φ a := fun a => by
    simp only [f, dite_eq_left a.2]
  have f1 : ∀ b : {y // Orb P x1 y}, f b = φ.symm b := fun b => by
    have : ¬ Orb P x0 b := fun h => hdisj _ h b.2
    simp only [f, dite_eq_right this, dite_eq_left b.2]
  have f2 : ∀ y, ¬ Orb P x0 y → ¬ Orb P x1 y → f y = y := fun y h h' => by
    simp only [f, dite_eq_right h, dite_eq_right h']
  have finv : Function.Involutive f := by
    intro y
    by_cases h : Orb P x0 y
    · rw [f0 ⟨y, h⟩, f1, Equiv.symm_apply_apply]
    by_cases h' : Orb P x1 y
    · rw [f1 ⟨y, h'⟩, f0, Equiv.apply_symm_apply]
    rw [f2 y h h', f2 y h h']
  set τ : Perm α := finv.toPerm f with hτ
  have τa : ∀ y, τ y = f y := fun _ => rfl
  have τ2 : τ * τ = 1 := Equiv.ext fun y => finv y
  have τinv : τ⁻¹ = τ := inv_eq_of_mul_eq_one_right τ2
  have hconj : ∀ h ∈ (P : Subgroup (Perm α)), τ * h * τ⁻¹ ∈ (P : Subgroup (Perm α)) := by
    intro h hh
    rw [τinv]
    apply mem_of_local
    intro x
    by_cases hx : Orb P x0 x
    · obtain ⟨k, hk⟩ := conj1 ⟨h, hh⟩
      refine ⟨k, k.2, fun y hy => ?_⟩
      have hy0 : Orb P x0 y := orb_trans P hx hy
      have e : τ y = (φ ⟨y, hy0⟩ : α) := f0 ⟨y, hy0⟩
      show τ (h (τ y)) = (k : Perm α) y
      rw [e]
      have e2 : h (φ ⟨y, hy0⟩ : α) = (φ (res P x0 k ⟨y, hy0⟩) : α) := by
        rw [hk]; rfl
      rw [e2, τa, f1, Equiv.symm_apply_apply]; rfl
    by_cases hx' : Orb P x1 x
    · obtain ⟨k, hk⟩ := conj2 ⟨h, hh⟩
      refine ⟨k, k.2, fun y hy => ?_⟩
      have hy1 : Orb P x1 y := orb_trans P hx' hy
      have e : τ y = (φ.symm ⟨y, hy1⟩ : α) := f1 ⟨y, hy1⟩
      show τ (h (τ y)) = (k : Perm α) y
      rw [e]
      have e2 : h (φ.symm ⟨y, hy1⟩ : α) = (φ.symm (res P x1 k ⟨y, hy1⟩) : α) := by
        rw [hk]; rfl
      rw [e2, τa, f0, Equiv.apply_symm_apply]; rfl
    refine ⟨h, hh, fun y hy => ?_⟩
    have n0 : ¬ Orb P x0 y := fun k => hx (orb_trans P k (orb_symm P hy))
    have n1 : ¬ Orb P x1 y := fun k => hx' (orb_trans P k (orb_symm P hy))
    show τ (h (τ y)) = h y
    have e : τ y = y := f2 y n0 n1
    rw [e, τa, f2]
    · rwa [orb_act P hh]
    · rwa [orb_act P hh]
  have hτn : τ ∈ normalizer ((P : Subgroup (Perm α)) : Set (Perm α)) := by
    rw [mem_normalizer_iff]
    intro h
    refine ⟨hconj h, fun hh => ?_⟩
    have := hconj _ hh
    have e : τ * (τ * h * τ⁻¹) * τ⁻¹ = h := by
      rw [τinv]
      simp only [mul_assoc, τ2, mul_one]
      rw [← mul_assoc, τ2, one_mul]
    rwa [e] at this
  have hτP : τ ∈ (P : Subgroup (Perm α)) :=
    mem_of_two_element P τ hτn 1 (by rw [pow_one, pow_two, τ2])
  have h1 : Orb P x0 (τ x0) := ⟨τ, hτP, rfl⟩
  have h2 : Orb P x1 (τ x0) := by
    have : τ x0 = (φ ⟨x0, orb_refl P x0⟩ : α) := f0 ⟨x0, orb_refl P x0⟩
    rw [this]
    exact (φ ⟨x0, orb_refl P x0⟩).2
  exact hdisj _ h1 h2

end

/-- No non-identity element of odd order normalises a Sylow 2-subgroup of a symmetric group. -/
theorem odd_normaliser (n : ℕ) : ∀ (α : Type) [Fintype α] [DecidableEq α],
    Fintype.card α = n → ∀ (P : Sylow 2 (Perm α)) (g : Perm α),
    g ∈ normalizer ((P : Subgroup (Perm α)) : Set (Perm α)) → Odd (orderOf g) → g = 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α _ _ hn P g hg hodd
  classical
  have hgP := mem_normalizer_iff.1 hg
  have orbg : ∀ x y, Orb P x y → Orb P (g x) (g y) := by
    rintro x y ⟨h, hh, rfl⟩
    exact ⟨g * h * g⁻¹, (hgP h).1 hh, by simp⟩
  have orbg' : ∀ x y, Orb P (g x) (g y) → Orb P x y := by
    rintro x y ⟨h, hh, e⟩
    refine ⟨g⁻¹ * h * g, (hgP _).2 ?_, ?_⟩
    · have e' : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
      rwa [e']
    · simp [e]
  have gfix : ∀ x, Orb P x (g x) := by
    intro x
    apply orb_of_card P
    refine Nat.card_congr (g.subtypeEquiv fun y => ?_)
    exact ⟨orbg x y, orbg' x y⟩
  by_cases htr : ∀ x y, Orb P x y
  swap
  · push Not at htr
    obtain ⟨a, b, hab⟩ := htr
    ext x
    have hlt : Fintype.card {y // Orb P x y} < n := by
      rw [← hn]
      have : ∃ z, ¬ Orb P x z := by
        by_contra h
        push Not at h
        exact hab (orb_trans P (orb_symm P (h a)) (h b))
      obtain ⟨z, hz⟩ := this
      exact Fintype.card_subtype_lt hz
    have inv : ∀ y, Orb P x (g y) ↔ Orb P x y := fun y =>
      ⟨fun h => orb_trans P h (orb_symm P (gfix y)), fun h => orb_trans P h (gfix y)⟩
    set g' : Perm {y // Orb P x y} := g.subtypePerm inv with hg'
    have hmem : ∀ q ∈ (res P x).range, g' * q * g'⁻¹ ∈ (res P x).range ∧
        g'⁻¹ * q * g' ∈ (res P x).range := by
      rintro q ⟨h, rfl⟩
      have h1 := (hgP h).1 h.2
      have h2 : g⁻¹ * (h : Perm α) * g ∈ (P : Subgroup (Perm α)) := by
        have := (mem_normalizer_iff.1 (inv_mem hg) (h : Perm α)).1 h.2
        rwa [inv_inv] at this
      refine ⟨⟨⟨_, h1⟩, ?_⟩, ⟨⟨_, h2⟩, ?_⟩⟩
      · ext y; rfl
      · ext y; rfl
    have hn' : g' ∈ normalizer (((resSylow P x : Sylow 2 (Perm {y // Orb P x y})) :
        Subgroup (Perm {y // Orb P x y})) : Set (Perm {y // Orb P x y})) := by
      rw [mem_normalizer_iff]
      intro q
      refine ⟨fun h => (hmem q h).1, fun h => ?_⟩
      have := (hmem _ h).2
      have e : g'⁻¹ * (g' * q * g'⁻¹) * g' = q := by group
      rwa [e] at this
    have hodd' : Odd (orderOf g') := by
      refine hodd.of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)
      rw [hg', Perm.subtypePerm_pow]
      ext y
      simp [pow_orderOf_eq_one]
    have := ih _ hlt {y // Orb P x y} rfl (resSylow P x) g' hn' hodd'
    have h3 := Equiv.congr_fun this ⟨x, orb_refl P x⟩
    exact congrArg Subtype.val h3
  · rcases subsingleton_or_nontrivial α with hs | hnt
    · exact Subsingleton.elim _ _
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have : Nontrivial (P : Subgroup (Perm α)) := by
      obtain ⟨h, hh, e⟩ := htr a b
      refine ⟨⟨⟨h, hh⟩, 1, fun c => hab ?_⟩⟩
      have : h = 1 := congrArg Subtype.val c
      simpa [this] using e
    have hcentre : ∃ z : Perm α, z ∈ (P : Subgroup (Perm α)) ∧
        (∀ h ∈ (P : Subgroup (Perm α)), h * z = z * h) ∧ z * z = 1 ∧ z ≠ 1 := by
      have hc := P.isPGroup.center_nontrivial
      have hpc : IsPGroup 2 (center (P : Subgroup (Perm α))) := P.isPGroup.to_subgroup _
      obtain ⟨m, hm0, hm⟩ := hpc.nontrivial_iff_card.1 hc
      have h2 : 2 ∣ Nat.card (center (P : Subgroup (Perm α))) := by
        rw [hm]; exact dvd_pow_self 2 hm0.ne'
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h2
      refine ⟨((z : (P : Subgroup (Perm α))) : Perm α), z.1.2, fun h hh => ?_, ?_, ?_⟩
      · exact congrArg Subtype.val (mem_center_iff.1 z.2 ⟨h, hh⟩)
      · have : z ^ 2 = 1 := by
          have := pow_orderOf_eq_one z
          rwa [hz] at this
        rw [pow_two] at this
        exact congrArg (fun w : center (P : Subgroup (Perm α)) =>
          ((w : (P : Subgroup (Perm α))) : Perm α)) this
      · intro h
        have : z = 1 := Subtype.ext (Subtype.ext h)
        rw [this, orderOf_one] at hz
        exact absurd hz (by decide)
    obtain ⟨z, hzP, hzc, hz2, hz1⟩ := hcentre
    have free : ∀ w : Perm α, (∀ h ∈ (P : Subgroup (Perm α)), h * w = w * h) →
        ∀ x, w x = x → w = 1 := by
      intro w hw x hx
      ext y
      obtain ⟨h, hh, rfl⟩ := htr x y
      have := Equiv.congr_fun (hw h hh) x
      simp only [Perm.mul_apply, hx] at this
      simpa using this.symm
    have zfree : ∀ x, z x ≠ x := fun x h => hz1 (free z hzc x h)
    have zz : ∀ x, z (z x) = x := fun x => Equiv.congr_fun hz2 x
    let s : Setoid α :=
      { r := fun x y => y = x ∨ y = z x
        iseqv := by
          refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
          · rintro x y (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (zz x).symm
          · rintro x y w (rfl | rfl) (rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (zz x) }
    let β := Quotient s
    have hβ : ∀ x y : α, (Quotient.mk s x = Quotient.mk s y) ↔ (y = x ∨ y = z x) :=
      fun x y => Quotient.eq
    let S : Subgroup (Perm α) := centralizer {z}
    have memS : ∀ σ : Perm α, σ ∈ S ↔ ∀ x, z (σ x) = σ (z x) := by
      intro σ
      rw [mem_centralizer_singleton_iff]
      constructor
      · intro h x; exact (Equiv.congr_fun h x).symm
      · intro h; exact Equiv.ext fun x => (h x).symm
    have compat : ∀ σ : S, ∀ x y : α, (y = x ∨ y = z x) →
        ((σ : Perm α) y = (σ : Perm α) x ∨ (σ : Perm α) y = z ((σ : Perm α) x)) := by
      rintro σ x y (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ((memS _).1 σ.2 x).symm
    let desc : S → β → β := fun σ => Quotient.map (σ : Perm α) (fun x y h => compat σ x y h)
    have descm : ∀ σ x, desc σ (Quotient.mk s x) = Quotient.mk s ((σ : Perm α) x) :=
      fun _ _ => rfl
    have descmul : ∀ σ τ b, desc (σ * τ) b = desc σ (desc τ b) := by
      intro σ τ b
      induction b using Quotient.inductionOn
      rfl
    have desc1 : ∀ b, desc 1 b = b := by
      intro b
      induction b using Quotient.inductionOn
      rfl
    let q : S →* Perm β :=
      { toFun := fun σ =>
          { toFun := desc σ
            invFun := desc σ⁻¹
            left_inv := fun b => by rw [← descmul, inv_mul_cancel, desc1]
            right_inv := fun b => by rw [← descmul, mul_inv_cancel, desc1] }
        map_one' := Equiv.ext desc1
        map_mul' := fun σ τ => Equiv.ext (descmul σ τ) }
    have qm : ∀ σ x, q σ (Quotient.mk s x) = Quotient.mk s ((σ : Perm α) x) := fun _ _ => rfl
    have qsurj : Function.Surjective q := by
      intro π
      have rep : ∀ b : β, Quotient.mk s b.out = b := fun b => Quotient.out_eq b
      let e : β × Bool → α := fun p => if p.2 then z p.1.out else p.1.out
      have eclass : ∀ p, Quotient.mk s (e p) = p.1 := by
        rintro ⟨b, t⟩
        cases t
        · exact rep b
        · show Quotient.mk s (z b.out) = b
          refine Eq.trans ?_ (rep b)
          exact ((hβ _ _).2 (Or.inr rfl)).symm
      have ebij : Function.Bijective e := by
        constructor
        · rintro ⟨b, t⟩ ⟨b', t'⟩ h
          have hb : b = b' := by
            have := congrArg (Quotient.mk s) h
            rwa [eclass, eclass] at this
          subst hb
          cases t <;> cases t'
          · rfl
          · exact absurd h.symm (zfree _)
          · exact absurd h (zfree _)
          · rfl
        · intro x
          rcases (hβ _ _).1 (rep (Quotient.mk s x)) with h | h
          · exact ⟨(Quotient.mk s x, false), h.symm⟩
          · exact ⟨(Quotient.mk s x, true), h.symm⟩
      let E := Equiv.ofBijective e ebij
      let σ : Perm α := E.permCongr (π.prodCongr (Equiv.refl Bool))
      have σe : ∀ p : β × Bool, σ (e p) = e (π p.1, p.2) := by
        intro p
        show E ((π.prodCongr (Equiv.refl Bool)) (E.symm (E p))) = _
        rw [E.symm_apply_apply]; rfl
      have ze : ∀ p : β × Bool, z (e p) = e (p.1, !p.2) := by
        rintro ⟨b, t⟩
        cases t
        · rfl
        · exact zz _
      have σS : σ ∈ S := by
        rw [memS]
        intro x
        obtain ⟨p, rfl⟩ := ebij.2 x
        rw [σe, ze, ze, σe]
      refine ⟨⟨σ, σS⟩, Equiv.ext fun b => ?_⟩
      conv_lhs => rw [← rep b]
      rw [qm]
      show Quotient.mk s (σ (e (b, false))) = π b
      rw [σe, eclass]
    have hPS : (P : Subgroup (Perm α)) ≤ S := fun h hh => by
      show h ∈ centralizer {z}
      rw [mem_centralizer_singleton_iff]; exact hzc h hh
    let PS : Sylow 2 S := P.subtype hPS
    have flips : ∀ x, Equiv.swap x (z x) ∈ (P : Subgroup (Perm α)) := by
      intro x
      have hsw : Equiv.swap x (z x) ∈ S := by
        rw [memS]
        intro y
        rw [← z.injective.swap_apply, zz, Equiv.swap_comm]
      have qsw : (⟨_, hsw⟩ : S) ∈ q.ker := by
        refine Equiv.ext fun b => ?_
        induction b using Quotient.inductionOn with
        | _ y =>
          show Quotient.mk s (Equiv.swap x (z x) y) = Quotient.mk s y
          symm
          rw [hβ, Equiv.swap_apply_def]
          split_ifs with h1 h2
          · subst h1; exact Or.inr rfl
          · subst h2; exact Or.inr (zz x).symm
          · exact Or.inl rfl
      have hker : IsPGroup 2 q.ker := by
        rintro ⟨σ, hσ⟩
        refine ⟨1, Subtype.ext (Subtype.ext (Equiv.ext fun y => ?_))⟩
        have h1 : ∀ y, (σ : Perm α) y = y ∨ (σ : Perm α) y = z y := by
          intro y
          have := Equiv.congr_fun hσ (Quotient.mk s y)
          rw [qm] at this
          exact (hβ _ _).1 this.symm
        show (σ : Perm α) ((σ : Perm α) y) = y
        rcases h1 y with h | h
        · rw [h, h]
        · rw [h, ← (memS _).1 σ.2, h, zz]
      have hsup := IsPGroup.to_sup_of_normal_right' (H := (PS : Subgroup S)) (K := q.ker)
        PS.isPGroup hker (by rw [normalizer_eq_top]; exact le_top)
      have := (PS.maximal_isPGroup.eq_of_le hsup le_sup_left).symm
      have h2 : (⟨_, hsw⟩ : S) ∈ (PS : Subgroup S) := by
        rw [← this]; exact Subgroup.mem_sup_right qsw
      exact h2
    have uniq : ∀ w ∈ (P : Subgroup (Perm α)), (∀ h ∈ (P : Subgroup (Perm α)), h * w = w * h) →
        w ≠ 1 → w = z := by
      intro w _ hwc hw1
      have hwa : w a ≠ a := fun h => hw1 (free w hwc a h)
      by_cases h : w a = z a
      · have : z⁻¹ * w = 1 := by
          refine free _ (fun h' hh' => ?_) a (by simp [h])
          have hz' : h' * z⁻¹ = z⁻¹ * h' := (Commute.inv_right (hzc h' hh')).eq
          rw [← mul_assoc, hz', mul_assoc, hwc h' hh', mul_assoc]
        exact (inv_mul_eq_one.1 this).symm
      · have := Equiv.congr_fun (hwc _ (flips a)) a
        simp only [Perm.mul_apply, Equiv.swap_apply_left] at this
        rw [Equiv.swap_apply_of_ne_of_ne hwa h] at this
        exact absurd (w.injective this).symm (zfree a)
    have gz : g * z * g⁻¹ = z := by
      apply uniq
      · exact (hgP z).1 hzP
      · intro h hh
        have hh' : g⁻¹ * h * g ∈ (P : Subgroup (Perm α)) := by
          have := (mem_normalizer_iff.1 (inv_mem hg) h).1 hh
          rwa [inv_inv] at this
        have := congrArg (fun t => g * t * g⁻¹) (hzc _ hh')
        simpa [mul_assoc] using this
      · intro h
        exact hz1 (conj_eq_one_iff.1 h)
    have gS : g ∈ S := by
      show g ∈ centralizer {z}
      rw [mem_centralizer_singleton_iff]
      show g * z = z * g
      have := congrArg (fun t => t * g) gz
      simpa [mul_assoc] using this
    have hlt : Fintype.card β < n := by
      rw [← hn]
      refine Fintype.card_lt_of_surjective_not_injective (Quotient.mk s)
        Quotient.mk_surjective (fun h => ?_)
      have : Quotient.mk s a = Quotient.mk s (z a) := (hβ _ _).2 (Or.inr rfl)
      exact zfree a (h this).symm
    let Pβ : Sylow 2 (Perm β) := PS.mapSurjective qsurj
    have hgn : q ⟨g, gS⟩ ∈ normalizer ((Pβ : Subgroup (Perm β)) : Set (Perm β)) := by
      have h1 : (⟨g, gS⟩ : S) ∈ normalizer ((PS : Subgroup S) : Set S) := by
        rw [mem_normalizer_iff]
        intro h
        exact hgP (h : Perm α)
      have h2 := le_normalizer_map q (mem_map_of_mem q h1)
      exact h2
    have hodd' : Odd (orderOf (q ⟨g, gS⟩)) := by
      refine hodd.of_dvd_nat ((orderOf_map_dvd q _).trans ?_)
      rw [Subgroup.orderOf_mk]
    have hq1 := ih _ hlt β rfl Pβ _ hgn hodd'
    have gpair : ∀ x, g x = x ∨ g x = z x := by
      intro x
      have := Equiv.congr_fun hq1 (Quotient.mk s x)
      rw [qm] at this
      exact (hβ _ _).1 this.symm
    apply eq_one_of_odd g hodd
    ext x
    rw [pow_two]
    show g (g x) = x
    rcases gpair x with h | h
    · rw [h, h]
    · rw [h, ← (memS _).1 gS, h, zz]

/-- A Sylow 2-subgroup of a finite symmetric group is its own normaliser. -/
theorem self_normalising (α : Type) [Fintype α] [DecidableEq α] (P : Sylow 2 (Perm α)) :
    normalizer ((P : Subgroup (Perm α)) : Set (Perm α)) = P := by
  refine le_antisymm (fun g hg => ?_) le_normalizer
  have hpos : orderOf g ≠ 0 := (orderOf_pos g).ne'
  obtain ⟨a, m, hm, e⟩ := Nat.exists_eq_two_pow_mul_odd hpos
  have h1 : g ^ (2 ^ a) = 1 := by
    refine odd_normaliser _ α rfl P _ (pow_mem hg _) ?_
    refine hm.of_dvd_nat (orderOf_dvd_of_pow_eq_one ?_)
    rw [← pow_mul, ← e, pow_orderOf_eq_one]
  exact mem_of_two_element P g hg a h1

theorem card_sylow_of {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (k m : ℕ) (h : Nat.card G = p ^ k * m) (hm : ¬ p ∣ m) : Nat.card P = p ^ k := by
  have hp : p.Prime := Fact.out
  have hm0 : m ≠ 0 := fun h0 => hm (h0 ▸ dvd_zero p)
  rw [P.card_eq_multiplicity, h, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0,
    add_apply, hp.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

theorem n2_value (n k m : ℕ) (h : n.factorial = 2 ^ k * m) (hm : ¬ 2 ∣ m) :
    Nat.card (Sylow 2 (Perm (Fin n))) = m := by
  obtain ⟨P⟩ : Nonempty (Sylow 2 (Perm (Fin n))) := inferInstance
  have hG : Nat.card (Perm (Fin n)) = 2 ^ k * m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, h]
  rw [P.card_eq_index_normalizer]
  show (normalizer ((P : Subgroup (Perm (Fin n))) : Set (Perm (Fin n)))).index = m
  rw [self_normalising]
  have h1 := (P : Subgroup (Perm (Fin n))).card_mul_index
  rw [card_sylow_of P k m hG hm, hG] at h1
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h1

/-- `x.grp.sylow.sylow-in-concrete-groups.17.solution` -/
theorem concrete17 :
    (Nat.card (Sylow 2 (Perm (Fin 2))) = 1 ∧ Nat.card (Sylow 2 (Perm (Fin 3))) = 3 ∧
      Nat.card (Sylow 2 (Perm (Fin 4))) = 3 ∧ Nat.card (Sylow 2 (Perm (Fin 5))) = 15 ∧
      Nat.card (Sylow 2 (Perm (Fin 6))) = 45 ∧ Nat.card (Sylow 2 (Perm (Fin 7))) = 315 ∧
      Nat.card (Sylow 2 (Perm (Fin 8))) = 315) ∧
    (∀ (n : ℕ) (P : Sylow 2 (Perm (Fin n))),
      normalizer ((P : Subgroup (Perm (Fin n))) : Set (Perm (Fin n))) = P) ∧
    (∀ (p n : ℕ), p.Prime → p ≠ 2 → p ≤ n → ∀ P : Sylow p (Perm (Fin n)),
      normalizer ((P : Subgroup (Perm (Fin n))) : Set (Perm (Fin n))) ≠ P) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun n P => self_normalising _ P, ?_⟩
  · exact n2_value 2 1 1 (by decide) (by decide)
  · exact n2_value 3 1 3 (by decide) (by decide)
  · exact n2_value 4 3 3 (by decide) (by decide)
  · exact n2_value 5 3 15 (by decide) (by decide)
  · exact n2_value 6 4 45 (by decide) (by decide)
  · exact n2_value 7 4 315 (by decide) (by decide)
  · exact n2_value 8 7 315 (by decide) (by decide)
  · intro p n hp hp2 hpn P hN
    have : Fact p.Prime := ⟨hp⟩
    have hn2 : 2 ≤ n := le_trans hp.two_le hpn
    have hodd : Odd p := hp.odd_of_ne_two hp2
    have hPA : (P : Subgroup (Perm (Fin n))) ≤ alternatingGroup (Fin n) := by
      intro g hg
      obtain ⟨k, hk⟩ := P.isPGroup ⟨g, hg⟩
      have hk' : g ^ (p ^ k) = 1 := congrArg Subtype.val hk
      rw [Perm.mem_alternatingGroup]
      have h1 := congrArg Perm.sign hk'
      rw [map_pow, map_one] at h1
      rcases Int.units_eq_one_or (Perm.sign g) with h | h
      · exact h
      · rw [h, (hodd.pow).neg_one_pow] at h1
        exact absurd h1 (by decide)
    have hfr := Sylow.normalizer_sup_eq_top (P.subtype hPA)
    have hmap : ((P.subtype hPA : Sylow p (alternatingGroup (Fin n))) :
        Subgroup (alternatingGroup (Fin n))).map (alternatingGroup (Fin n)).subtype = P := by
      rw [Sylow.coe_subtype, map_subgroupOf_eq_of_le hPA]
    rw [hmap, hN, sup_eq_right.2 hPA] at hfr
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    have : Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ ∈ alternatingGroup (Fin n) := by
      rw [hfr]; trivial
    rw [Perm.mem_alternatingGroup, Perm.sign_swap h01] at this
    exact absurd this (by decide)

/-! ### The Sylow subgroup of `S_{p^2}` -/

section
variable (p : ℕ) [Fact p.Prime]

/-- The triangular map with data `u` and `f`. -/
def w (u : ZMod p) (f : ZMod p → ZMod p) : Perm (ZMod p × ZMod p) where
  toFun x := (x.1 + u, x.2 + f x.1)
  invFun y := (y.1 - u, y.2 - f (y.1 - u))
  left_inv x := by simp
  right_inv y := by simp

theorem w_mul (u v : ZMod p) (f g : ZMod p → ZMod p) :
    w p u f * w p v g = w p (u + v) (fun x => g x + f (x + v)) := by
  refine Equiv.ext fun x => Prod.ext ?_ ?_
  · show x.1 + v + u = x.1 + (u + v)
    ring
  · show x.2 + g x.1 + f (x.1 + v) = x.2 + (g x.1 + f (x.1 + v))
    ring

theorem w_one : w p 0 0 = 1 := by
  refine Equiv.ext fun x => ?_
  simp [w]

theorem w_eq_one (u : ZMod p) (f : ZMod p → ZMod p) : w p u f = 1 ↔ u = 0 ∧ f = 0 := by
  constructor
  · intro h
    have h1 : ∀ x : ZMod p, (x + u, (0 : ZMod p) + f x) = (x, 0) := fun x =>
      Equiv.congr_fun h (x, 0)
    refine ⟨by simpa using congrArg Prod.fst (h1 0), funext fun x => ?_⟩
    simpa using congrArg Prod.snd (h1 x)
  · rintro ⟨rfl, rfl⟩; exact w_one p

theorem w_pow (u : ZMod p) (f : ZMod p → ZMod p) (m : ℕ) :
    w p u f ^ m = w p (m * u) (fun x => ∑ i ∈ Finset.range m, f (x + i * u)) := by
  induction m with
  | zero => simp [← Pi.zero_def, w_one]
  | succ m ih =>
    rw [pow_succ', ih, w_mul]
    congr 1
    · push_cast; ring
    · funext x
      rw [Finset.sum_range_succ]

theorem sum_shift (u : ZMod p) (hu : u ≠ 0) (f : ZMod p → ZMod p) (x : ZMod p) :
    ∑ i ∈ Finset.range p, f (x + i * u) = ∑ y, f y := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h1 : ∑ i ∈ Finset.range p, f (x + i * u) = ∑ i : ZMod p, f (x + i * u) := by
    refine Finset.sum_bij' (fun i _ => (i : ZMod p)) (fun i _ => i.val) (fun _ _ => Finset.mem_univ _)
      (fun i _ => Finset.mem_range.2 (ZMod.val_lt i)) (fun i hi => ?_)
      (fun i _ => ZMod.natCast_zmod_val i) (fun _ _ => rfl)
    exact ZMod.val_natCast_of_lt (Finset.mem_range.1 hi)
  rw [h1]
  exact Equiv.sum_comp ((Equiv.mulRight₀ u hu).trans (Equiv.addLeft x)) f

theorem w_order (u : ZMod p) (f : ZMod p → ZMod p) :
    orderOf (w p u f) = if u = 0 then (if f = 0 then 1 else p)
      else (if ∑ y, f y = 0 then p else p ^ 2) := by
  have hp : p.Prime := Fact.out
  have pz : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  by_cases hu : u = 0
  · rw [if_pos hu]
    by_cases hf : f = 0
    · rw [if_pos hf, hu, hf, w_one, orderOf_one]
    · rw [if_neg hf]
      apply orderOf_eq_prime
      · rw [w_pow, w_eq_one]
        refine ⟨by simp [hu], funext fun x => ?_⟩
        simp [hu, pz]
      · rw [Ne, w_eq_one]; exact fun h => hf h.2
  · rw [if_neg hu]
    have hne : w p u f ≠ 1 := by rw [Ne, w_eq_one]; exact fun h => hu h.1
    have hpow : w p u f ^ p = w p 0 (fun _ => ∑ y, f y) := by
      rw [w_pow]
      congr 1
      · simp [pz]
      · funext x; exact sum_shift p u hu f x
    by_cases hs : ∑ y, f y = 0
    · rw [if_pos hs]
      refine orderOf_eq_prime ?_ hne
      rw [hpow, w_eq_one]
      exact ⟨rfl, funext fun _ => hs⟩
    · rw [if_neg hs]
      apply orderOf_eq_prime_pow (n := 1)
      · rw [pow_one, hpow, w_eq_one]
        exact fun h => hs (congrFun h.2 0)
      · rw [show p ^ (1 + 1) = p * p by ring, pow_mul, hpow, w_pow, w_eq_one]
        refine ⟨by simp, funext fun x => ?_⟩
        simp [pz]

def W2 : Subgroup (Perm (ZMod p × ZMod p)) :=
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  { carrier := Set.range fun a : ZMod p × (ZMod p → ZMod p) => w p a.1 a.2
    one_mem' := ⟨(0, 0), w_one p⟩
    mul_mem' := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨(_, _), (w_mul p _ _ _ _).symm⟩
    inv_mem' := by
      rintro _ ⟨a, rfl⟩
      refine ⟨(-a.1, fun x => -a.2 (x - a.1)), (inv_eq_of_mul_eq_one_right ?_).symm⟩
      show w p a.1 a.2 * w p (-a.1) (fun x => -a.2 (x - a.1)) = 1
      rw [w_mul, w_eq_one]
      refine ⟨by ring, funext fun x => ?_⟩
      show -a.2 (x - a.1) + a.2 (x + -a.1) = 0
      rw [← sub_eq_add_neg]; ring }

theorem w_inj : Function.Injective fun a : ZMod p × (ZMod p → ZMod p) => w p a.1 a.2 := by
  rintro ⟨u, f⟩ ⟨v, g⟩ h
  have h1 : ∀ x : ZMod p, (x + u, (0 : ZMod p) + f x) = (x + v, 0 + g x) := fun x =>
    Equiv.congr_fun h (x, 0)
  refine Prod.ext (by simpa using congrArg Prod.fst (h1 0)) (funext fun x => ?_)
  simpa using congrArg Prod.snd (h1 x)

theorem count_W2 (P : Perm (ZMod p × ZMod p) → Prop) (Q : ZMod p × (ZMod p → ZMod p) → Prop)
    (h : ∀ a, P (w p a.1 a.2) ↔ Q a) :
    Nat.card {g : W2 p // P g} = Nat.card {a // Q a} := by
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun a => ⟨⟨w p a.1.1 a.1.2, ⟨a.1, rfl⟩⟩, (h a.1).2 a.2⟩) ⟨?_, ?_⟩)
  · rintro a b e
    exact Subtype.ext (w_inj p (congrArg (fun g => (g.1 : Perm (ZMod p × ZMod p))) e))
  · rintro ⟨⟨_, a, rfl⟩, hg⟩
    exact ⟨⟨a, (h a).1 hg⟩, rfl⟩

/-- `x.grp.sylow.sylow-in-concrete-groups.16.solution` -/
theorem concrete16 :
    (∃ P : Sylow p (Perm (ZMod p × ZMod p)), (P : Subgroup _) = W2 p) ∧
    Nat.card (W2 p) = p ^ (p + 1) ∧
    Nat.card {g : W2 p // orderOf (g : Perm (ZMod p × ZMod p)) = p ^ 2}
      = (p - 1) ^ 2 * p ^ (p - 1) ∧
    Nat.card {g : W2 p // orderOf (g : Perm (ZMod p × ZMod p)) = p}
      = p ^ p - 1 + (p - 1) * p ^ (p - 1) ∧
    (∀ g ∈ W2 p, orderOf g = 1 ∨ orderOf g = p ∨ orderOf g = p ^ 2) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have hp2 : p ≠ p ^ 2 := by
    have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
    rw [pow_two]; omega
  have hpone : p ≠ 1 := hp.one_lt.ne'
  have hp2one : p ^ 2 ≠ 1 := (Nat.one_lt_pow two_ne_zero hp.one_lt).ne'
  have hW : Nat.card (W2 p) = p ^ (p + 1) := by
    have := count_W2 p (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial),
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial)] at this
    rw [this, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, ZMod.card,
      pow_succ']
  have hsyl : ∃ P : Sylow p (Perm (ZMod p × ZMod p)), (P : Subgroup _) = W2 p := by
    refine ⟨Sylow.ofCard (W2 p) ?_, rfl⟩
    rw [hW]
    congr 1
    have hG : Nat.card (Perm (ZMod p × ZMod p)) = (p ^ 2).factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_prod, ZMod.card, pow_two]
    rw [hG, Nat.factorization_def _ hp]
    have h1 := sub_one_mul_padicValNat_factorial (p := p) (n := p ^ 2)
    have h2 : (p.digits (p ^ 2)).sum = 1 := by
      have := Nat.digits_base_pow_mul (b := p) (k := 2) (m := 1) hp.one_lt one_pos
      rw [mul_one] at this
      rw [this, Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
      rfl
    rw [h2] at h1
    have h3 : (p - 1) * (p + 1) = p ^ 2 - 1 := by
      rw [mul_comm, show p ^ 2 - 1 = p ^ 2 - 1 ^ 2 by rw [one_pow], Nat.sq_sub_sq]
    have : 0 < p - 1 := by have := hp.two_le; omega
    exact Nat.eq_of_mul_eq_mul_left this (h3.trans (h1 hp).symm)
  -- the functions of sum zero
  have hker : Nat.card {f : ZMod p → ZMod p // ∑ y, f y = 0} = p ^ (p - 1) := by
    let φ : (ZMod p → ZMod p) →+ ZMod p :=
      { toFun := fun f => ∑ y, f y
        map_zero' := by simp
        map_add' := fun f g => by simp [Finset.sum_add_distrib] }
    have hs : Function.Surjective φ := fun c => ⟨Pi.single 0 c, by simp [φ]⟩
    have h1 := φ.ker.card_mul_index
    rw [AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hs, AddSubgroup.card_top,
      Nat.card_eq_fintype_card (α := ZMod p → ZMod p), Fintype.card_fun, ZMod.card] at h1
    rw [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h1
    conv_rhs at h1 => rw [← hp1, pow_succ]
    rw [hp1] at h1
    exact Nat.eq_of_mul_eq_mul_right hp.pos h1
  have hfun : Fintype.card (ZMod p → ZMod p) = p ^ p := by rw [Fintype.card_fun, ZMod.card]
  have hker' : (Finset.univ.filter fun f : ZMod p → ZMod p => ∑ y, f y = 0).card = p ^ (p - 1) := by
    rw [← hker, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hnker : (Finset.univ.filter fun f : ZMod p → ZMod p => ¬ ∑ y, f y = 0).card
      = (p - 1) * p ^ (p - 1) := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun f : ZMod p → ZMod p => ∑ y, f y = 0)
    rw [hker', Finset.card_univ, hfun] at this
    have e : p ^ p = (p - 1) * p ^ (p - 1) + p ^ (p - 1) := by
      conv_lhs => rw [← hp1, pow_succ']
      rw [hp1, ← Nat.succ_mul, Nat.succ_eq_add_one, hp1]
    omega
  have hu : (Finset.univ.filter fun u : ZMod p => u ≠ 0).card = p - 1 := by
    rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card]
  refine ⟨hsyl, hW, ?_, ?_, ?_⟩
  · rw [count_W2 p (fun g => orderOf g = p ^ 2) (fun a => a.1 ≠ 0 ∧ ¬ ∑ y, a.2 y = 0),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    · have : (Finset.univ.filter fun a : ZMod p × (ZMod p → ZMod p) =>
          a.1 ≠ 0 ∧ ¬ ∑ y, a.2 y = 0)
          = (Finset.univ.filter fun u : ZMod p => u ≠ 0) ×ˢ
            (Finset.univ.filter fun f : ZMod p → ZMod p => ¬ ∑ y, f y = 0) := by
        ext a; simp
      rw [this, Finset.card_product, hu, hnker]; ring
    · intro a
      rw [w_order]
      split_ifs with h1 h2 h3 <;> simp [*, hp2, hp2one.symm]
  · rw [count_W2 p (fun g => orderOf g = p)
        (fun a => (a.1 = 0 ∧ a.2 ≠ 0) ∨ (a.1 ≠ 0 ∧ ∑ y, a.2 y = 0)),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    · have : (Finset.univ.filter fun a : ZMod p × (ZMod p → ZMod p) =>
          (a.1 = 0 ∧ a.2 ≠ 0) ∨ (a.1 ≠ 0 ∧ ∑ y, a.2 y = 0))
          = ({0} : Finset (ZMod p)) ×ˢ
              (Finset.univ.filter fun f : ZMod p → ZMod p => f ≠ 0) ∪
            (Finset.univ.filter fun u : ZMod p => u ≠ 0) ×ˢ
              (Finset.univ.filter fun f : ZMod p → ZMod p => ∑ y, f y = 0) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
          Finset.mem_univ, true_and]
      rw [this, Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product, hu, hker',
        Finset.card_singleton, one_mul, Finset.filter_ne', Finset.card_erase_of_mem
          (Finset.mem_univ _), Finset.card_univ, hfun]
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_filter] at h1 h2
      exact h2.1.2 h1.1
    · intro a
      rw [w_order]
      split_ifs with h1 h2 h3 <;> simp [*, hp2.symm, hpone.symm]
  · rintro g ⟨a, rfl⟩
    show orderOf (w p a.1 a.2) = 1 ∨ orderOf (w p a.1 a.2) = p ∨ orderOf (w p a.1 a.2) = p ^ 2
    rw [w_order]
    split_ifs <;> simp

end

/-! ### The stabiliser of a set of points -/

/-- `x.grp.sylow.sylow-in-concrete-groups.18.solution` -/
theorem concrete18 :
    (∀ (p m l : ℕ), p.Prime →
      ((∃ P : Sylow p (Perm (Fin (m + l))),
          (P : Subgroup (Perm (Fin (m + l)))) ≤ MulAction.stabilizer (Perm (Fin (m + l)))
            (Finset.univ.filter fun i : Fin (m + l) => (i : ℕ) < m))
        ↔ ¬ p ∣ (m + l).choose m)) ∧
    (∀ (p m l b : ℕ), p.Prime → Nat.log p (m + l) < b →
      padicValNat p ((m + l).choose m)
        = ((Finset.Ico 1 b).filter fun i => p ^ i ≤ m % p ^ i + l % p ^ i).card) ∧
    (∀ m, 1 ≤ m → m ≤ 5 → (¬ 2 ∣ Nat.choose 6 m ↔ m = 2 ∨ m = 4)) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · intro p m l b hp hb
    have : Fact p.Prime := ⟨hp⟩
    have := padicValNat_choose (p := p) (n := m + l) (k := m) (b := b) (Nat.le_add_right _ _) hb
    rw [Nat.add_sub_cancel_left] at this
    rw [Nat.padicValNat_def]
    exact this
  · intro m h1 h5
    interval_cases m <;> decide
  intro p m l hp
  have : Fact p.Prime := ⟨hp⟩
  set s : Finset (Fin (m + l)) := Finset.univ.filter fun i : Fin (m + l) => (i : ℕ) < m with hs
  set Y := MulAction.stabilizer (Perm (Fin (m + l))) s with hY
  have scard : s.card = m := by
    rw [hs, Fin.card_filter_val_lt, min_eq_right (Nat.le_add_right _ _)]
  have orbit : MulAction.orbit (Perm (Fin (m + l))) s
      = (↑(Finset.powersetCard m (Finset.univ : Finset (Fin (m + l)))) :
          Set (Finset (Fin (m + l)))) := by
    ext t
    rw [Finset.mem_coe, Finset.mem_powersetCard_univ]
    constructor
    · rintro ⟨g, rfl⟩
      show (g • s).card = m
      rw [Finset.card_smul_finset, scard]
    · intro ht
      have e : {x // x ∈ s} ≃ {x // x ∈ t} := Finset.equivOfCardEq (by rw [scard, ht])
      refine ⟨e.extendSubtype, ?_⟩
      show e.extendSubtype • s = t
      refine Finset.eq_of_subset_of_card_le (fun y hy => ?_)
        (by rw [Finset.card_smul_finset, scard, ht])
      obtain ⟨x, hx, rfl⟩ := Finset.mem_smul_finset.1 hy
      exact e.extendSubtype_mem x hx
  have idx : Y.index = (m + l).choose m := by
    rw [hY, MulAction.index_stabilizer, orbit, Set.ncard_coe_finset, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  rw [← idx]
  constructor
  · rintro ⟨P, hP⟩ h
    exact P.not_dvd_index (h.trans (index_dvd_of_le hP))
  · intro h
    obtain ⟨Q⟩ : Nonempty (Sylow p Y) := inferInstance
    have hQ : Nat.card ((Q : Subgroup Y).map Y.subtype)
        = p ^ (Nat.card (Perm (Fin (m + l)))).factorization p := by
      rw [card_map_of_injective Y.subtype_injective, Q.card_eq_multiplicity, ← Y.card_mul_index,
        Nat.factorization_mul Nat.card_pos.ne' Y.index_ne_zero_of_finite, add_apply,
        Nat.factorization_eq_zero_of_not_dvd h, add_zero]
    exact ⟨Sylow.ofCard _ hQ, map_subtype_le _⟩

/-! ### First exercises -/

theorem cyclic_eq {G : Type*} [Group G] [Finite G] [IsCyclic G] (H K : Subgroup G)
    (h : Nat.card H = Nat.card K) : H = K := by
  classical
  have := Fintype.ofFinite G
  have key : ∀ L : Subgroup G, Nat.card L = Nat.card H →
      (L : Set G).toFinset = Finset.univ.filter fun x : G => x ^ Nat.card H = 1 := by
    intro L hL
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · rw [Set.mem_toFinset] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      have : (⟨x, hx⟩ : L) ^ Nat.card L = 1 := pow_card_eq_one'
      rw [← hL]; exact congrArg Subtype.val this
    · rw [Set.toFinset_card, ← Nat.card_eq_fintype_card]
      show _ ≤ Nat.card L
      rw [hL]
      exact IsCyclic.card_pow_eq_one_le Nat.card_pos
  have := (key H rfl).trans (key K h.symm).symm
  exact SetLike.coe_injective (Set.toFinset_inj.1 this)

theorem sylow_card_one_of_comm {G : Type*} [Group G] [Finite G] (hc : ∀ a b : G, a * b = b * a)
    (p : ℕ) [Fact p.Prime] : Nat.card (Sylow p G) = 1 := by
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have hn : (P : Subgroup G).Normal := ⟨fun x hx g => by
    rw [hc g x, mul_inv_cancel_right]; exact hx⟩
  have := Sylow.unique_of_normal P hn
  exact Nat.card_unique

/-- `x.grp.sylow.sylow-subgroups.01.solution` -/
theorem subgroups01 (G : Type*) [Group G] [Finite G] (g : G) (hg : ∀ x, x ∈ zpowers g)
    (hG : Nat.card G = 12) :
    (∀ H : Subgroup G, IsPGroup 2 H ↔ H = ⊥ ∨ H = zpowers (g ^ 6) ∨ H = zpowers (g ^ 3)) ∧
    (∀ H : Subgroup G, IsPGroup 3 H ↔ H = ⊥ ∨ H = zpowers (g ^ 4)) ∧
    (∀ H : Subgroup G, IsPGroup 5 H ↔ H = ⊥) ∧
    (∀ P : Sylow 2 G, (P : Subgroup G) = zpowers (g ^ 3)) ∧
    (∀ P : Sylow 3 G, (P : Subgroup G) = zpowers (g ^ 4)) ∧
    (∀ P : Sylow 5 G, (P : Subgroup G) = ⊥) ∧
    (zpowers (g ^ 3) : Set G) = {1, g ^ 3, g ^ 6, g ^ 9} ∧
    (zpowers (g ^ 4) : Set G) = {1, g ^ 4, g ^ 8} ∧
    Nat.card (Sylow 2 G) = 1 ∧ Nat.card (Sylow 3 G) = 1 ∧ Nat.card (Sylow 5 G) = 1 := by
  classical
  have : IsCyclic G := ⟨g, hg⟩
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have og : orderOf g = 12 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hG]
  have cz : ∀ k, k ∣ 12 → k ≠ 0 → Nat.card (zpowers (g ^ k)) = 12 / k := by
    intro k hk h0
    rw [Nat.card_zpowers, orderOf_pow_of_dvd h0 (og ▸ hk), og]
  have c6 : Nat.card (zpowers (g ^ 6)) = 2 := cz 6 (by norm_num) (by norm_num)
  have c3 : Nat.card (zpowers (g ^ 3)) = 4 := cz 3 (by norm_num) (by norm_num)
  have c4 : Nat.card (zpowers (g ^ 4)) = 3 := cz 4 (by norm_num) (by norm_num)
  have pg : ∀ (p : ℕ) [Fact p.Prime] (H : Subgroup G),
      IsPGroup p H ↔ ∃ n, Nat.card H = p ^ n := fun p _ H => IsPGroup.iff_card
  have dv : ∀ H : Subgroup G, Nat.card H ∣ 12 := fun H => hG ▸ H.card_subgroup_dvd_card
  have bnd : ∀ (p n : ℕ), 2 ≤ p → p ^ n ∣ 12 → n < 4 := by
    intro p n hp h
    by_contra hn
    have h1 : 2 ^ 4 ≤ p ^ n :=
      (Nat.pow_le_pow_left hp 4).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h2 : ∀ H : Subgroup G, IsPGroup 2 H ↔
      H = ⊥ ∨ H = zpowers (g ^ 6) ∨ H = zpowers (g ^ 3) := by
    intro H
    rw [pg 2]
    constructor
    · rintro ⟨n, hn⟩
      have hd := hn ▸ dv H
      have := bnd 2 n le_rfl hd
      interval_cases n
      · exact Or.inl (card_eq_one.1 hn)
      · exact Or.inr (Or.inl (cyclic_eq _ _ (hn.trans c6.symm)))
      · exact Or.inr (Or.inr (cyclic_eq _ _ (hn.trans c3.symm)))
      · exact absurd hd (by decide)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simpa using c6⟩
      · exact ⟨2, by simpa using c3⟩
  have h3 : ∀ H : Subgroup G, IsPGroup 3 H ↔ H = ⊥ ∨ H = zpowers (g ^ 4) := by
    intro H
    rw [pg 3]
    constructor
    · rintro ⟨n, hn⟩
      have hd := hn ▸ dv H
      have := bnd 3 n (by norm_num) hd
      interval_cases n
      · exact Or.inl (card_eq_one.1 hn)
      · exact Or.inr (cyclic_eq _ _ (hn.trans c4.symm))
      · exact absurd hd (by decide)
      · exact absurd hd (by decide)
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simpa using c4⟩
  have h5 : ∀ H : Subgroup G, IsPGroup 5 H ↔ H = ⊥ := by
    intro H
    rw [pg 5]
    constructor
    · rintro ⟨n, hn⟩
      have hd := hn ▸ dv H
      have := bnd 5 n (by norm_num) hd
      interval_cases n
      · exact card_eq_one.1 hn
      all_goals exact absurd hd (by decide)
    · rintro rfl
      exact ⟨0, by simp⟩
  have comm : ∀ a b : G, a * b = b * a := by
    intro a b
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 (hg a)
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 (hg b)
    exact zpow_mul_comm g i j
  have max : ∀ (p : ℕ) (P : Sylow p G) (K : Subgroup G), IsPGroup p K →
      (∀ H : Subgroup G, IsPGroup p H → H ≤ K) → (P : Subgroup G) = K :=
    fun p P K hK h => P.maximal_isPGroup.eq_of_le hK (h _ P.isPGroup)
  have le63 : zpowers (g ^ 6) ≤ zpowers (g ^ 3) := by
    rw [zpowers_le, show g ^ 6 = (g ^ 3) ^ 2 by rw [← pow_mul]]
    exact pow_mem (mem_zpowers _) 2
  have elems : ∀ (k d : ℕ), orderOf (g ^ k) = d →
      (zpowers (g ^ k) : Set G) = (fun i => (g ^ k) ^ i) '' Set.Iio d := by
    intro k d hd
    ext x
    rw [SetLike.mem_coe, (isOfFinOrder_of_finite (g ^ k)).mem_zpowers_iff_mem_range_orderOf,
      Finset.mem_image, hd]
    simp
  have o3 : orderOf (g ^ 3) = 4 := by rw [← Nat.card_zpowers, c3]
  have o4 : orderOf (g ^ 4) = 3 := by rw [← Nat.card_zpowers, c4]
  refine ⟨h2, h3, h5, ?_, ?_, ?_, ?_, ?_, sylow_card_one_of_comm comm 2,
    sylow_card_one_of_comm comm 3, sylow_card_one_of_comm comm 5⟩
  · intro P
    refine max 2 P _ ((h2 _).2 (Or.inr (Or.inr rfl))) (fun H hH => ?_)
    rcases (h2 H).1 hH with rfl | rfl | rfl
    exacts [bot_le, le63, le_rfl]
  · intro P
    refine max 3 P _ ((h3 _).2 (Or.inr rfl)) (fun H hH => ?_)
    rcases (h3 H).1 hH with rfl | rfl
    exacts [bot_le, le_rfl]
  · intro P
    exact (h5 _).1 P.isPGroup
  · rw [elems 3 4 o3, show Set.Iio 4 = {0, 1, 2, 3} by ext; simp; omega]
    simp [Set.image_insert_eq, ← pow_mul]
  · rw [elems 4 3 o4, show Set.Iio 3 = {0, 1, 2} by ext; simp; omega]
    simp [Set.image_insert_eq, ← pow_mul]

/-- If the Sylow `p`-subgroups have order `p`, they are counted by the elements of order `p`. -/
theorem count_order_p {G : Type*} [Group G] [Fintype G] [DecidableEq G] (p : ℕ) [Fact p.Prime]
    (h : ∀ P : Sylow p G, Nat.card P = p) :
    (Finset.univ.filter fun x : G => x ^ p = 1 ∧ x ≠ 1).card = Nat.card (Sylow p G) * (p - 1) := by
  classical
  have hp : p.Prime := Fact.out
  have := Fintype.ofFinite (Sylow p G)
  let S : Sylow p G → Finset G := fun P =>
    Finset.univ.filter fun x => x ∈ (P : Subgroup G) ∧ x ≠ 1
  have ord : ∀ x : G, x ^ p = 1 → x ≠ 1 → Nat.card (zpowers x) = p := fun x h1 h2 => by
    rw [Nat.card_zpowers, orderOf_eq_prime h1 h2]
  have sz : ∀ P, (S P).card = p - 1 := by
    intro P
    have e : S P = (Finset.univ.filter fun x => x ∈ (P : Subgroup G)).erase 1 := by
      ext x; simp [S, and_comm]
    rw [e, Finset.card_erase_of_mem (by simp), ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card]
    exact congrArg (· - 1) (h P)
  have gen : ∀ (P : Sylow p G) x, x ∈ (P : Subgroup G) → x ≠ 1 → zpowers x = (P : Subgroup G) := by
    intro P x hx h1
    have hle : zpowers x ≤ (P : Subgroup G) := zpowers_le.2 hx
    have hd := card_dvd_of_le hle
    rw [h P] at hd
    rcases (Nat.dvd_prime hp).1 hd with h2 | h2
    · exact absurd (zpowers_eq_bot.1 (card_eq_one.1 h2)) h1
    · exact eq_of_le_of_card_ge hle (by rw [h P, h2])
  have e : (Finset.univ.filter fun x : G => x ^ p = 1 ∧ x ≠ 1) = Finset.univ.biUnion S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S]
    constructor
    · rintro ⟨h1, h2⟩
      have : IsPGroup p (zpowers x) := IsPGroup.of_card (n := 1) (by rw [ord x h1 h2, pow_one])
      obtain ⟨P, hP⟩ := this.exists_le_sylow
      exact ⟨P, hP (mem_zpowers x), h2⟩
    · rintro ⟨P, hx, h2⟩
      refine ⟨?_, h2⟩
      have : (⟨x, hx⟩ : (P : Subgroup G)) ^ Nat.card (P : Subgroup G) = 1 := pow_card_eq_one'
      rw [h P] at this
      exact congrArg Subtype.val this
  rw [e, Finset.card_biUnion, Finset.sum_congr rfl (fun P _ => sz P), Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
  intro P _ Q _ hPQ
  rw [Function.onFun, Finset.disjoint_left]
  intro x hP hQ
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hP hQ
  exact hPQ (Sylow.ext ((gen P x hP.1 hP.2).symm.trans (gen Q x hQ.1 hQ.2)))

set_option maxRecDepth 20000 in
/-- `x.grp.sylow.sylow-subgroups.02.solution` -/
theorem subgroups02 :
    Nat.card (Sylow 3 (Perm (Fin 4))) = 4 ∧ Nat.card (Sylow 3 (Perm (Fin 5))) = 10 ∧
      Nat.card (Sylow 5 (Perm (Fin 5))) = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have g4 : Nat.card (Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  have g5 : Nat.card (Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have h := count_order_p (G := Perm (Fin 4)) 3 fun P => by
      simpa using card_sylow_of P 1 8 (by rw [g4]; norm_num) (by norm_num)
    have c : (Finset.univ.filter fun x : Perm (Fin 4) => x ^ 3 = 1 ∧ x ≠ 1).card = 8 := by
      decide +kernel
    omega
  · have h := count_order_p (G := Perm (Fin 5)) 3 fun P => by
      simpa using card_sylow_of P 1 40 (by rw [g5]; norm_num) (by norm_num)
    have c : (Finset.univ.filter fun x : Perm (Fin 5) => x ^ 3 = 1 ∧ x ≠ 1).card = 20 := by
      decide +kernel
    omega
  · have h := count_order_p (G := Perm (Fin 5)) 5 fun P => by
      simpa using card_sylow_of P 1 24 (by rw [g5]; norm_num) (by norm_num)
    have c : (Finset.univ.filter fun x : Perm (Fin 5) => x ^ 5 = 1 ∧ x ≠ 1).card = 24 := by
      decide +kernel
    omega

/-- In a `p`-group there is one Sylow `p`-subgroup. -/
theorem sylow_one_of_pgroup {G : Type*} [Group G] (p : ℕ) (h : IsPGroup p G) :
    Nat.card (Sylow p G) = 1 := by
  have top : ∀ P : Sylow p G, (P : Subgroup G) = ⊤ := fun P =>
    P.maximal_isPGroup.eq_of_le (h.to_subgroup ⊤) le_top
  obtain ⟨P⟩ : Nonempty (Sylow p G) := Sylow.nonempty
  have : Unique (Sylow p G) := ⟨⟨P⟩, fun Q => Sylow.ext ((top Q).trans (top P).symm)⟩
  exact Nat.card_unique

theorem all_primes_of_two_group {G : Type*} [Group G] [Finite G] (n : ℕ) (hG : Nat.card G = 2 ^ n)
    (p : ℕ) [Fact p.Prime] : Nat.card (Sylow p G) = 1 := by
  by_cases h : p = 2
  · subst h; exact sylow_one_of_pgroup 2 (IsPGroup.of_card hG)
  have hp : p.Prime := Fact.out
  have bot : ∀ P : Sylow p G, (P : Subgroup G) = ⊥ := by
    intro P
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.1 P.isPGroup
    have hd : p ^ k ∣ 2 ^ n := hk ▸ hG ▸ (P : Subgroup G).card_subgroup_dvd_card
    cases k with
    | zero => exact card_eq_one.1 (by simpa using hk)
    | succ k =>
      have : p ∣ 2 := hp.dvd_of_dvd_pow ((dvd_pow_self p k.succ_ne_zero).trans hd)
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this) h
  obtain ⟨P⟩ : Nonempty (Sylow p G) := inferInstance
  have : Unique (Sylow p G) := ⟨⟨P⟩, fun Q => Sylow.ext ((bot Q).trans (bot P).symm)⟩
  exact Nat.card_unique

theorem normal_of_unique {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (h : Nat.card (Sylow p G) = 1) (P : Sylow p G) : (P : Subgroup G).Normal := by
  have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.1 h).1
  exact P.normal_of_subsingleton

/-- A group of order 6 in which `n_2 = n_3 = 1` is abelian, and there every `p`-subgroup with
`n_p = 1` is normal. -/
theorem order_six_normal {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 6) (p : ℕ)
    [Fact p.Prime] (h : Nat.card (Sylow p G) = 1) (K : Subgroup G) (hK : IsPGroup p K) :
    K.Normal := by
  have hp : p.Prime := Fact.out
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hK
  have hd : p ^ n ∣ 6 := hn ▸ hG ▸ K.card_subgroup_dvd_card
  match n, hn, hd with
  | 0, hn, _ =>
    rw [pow_zero] at hn
    rw [card_eq_one.1 hn]
    infer_instance
  | 1, hn, hd =>
    rw [pow_one] at hn hd
    have hsq : ¬ p ^ 2 ∣ 6 := by
      intro h2
      have h3 := Nat.le_of_dvd (by norm_num) h2
      have : p ≤ 2 := by nlinarith
      have hp2 : p = 2 := le_antisymm this hp.two_le
      subst hp2
      exact absurd h2 (by decide)
    obtain ⟨m, hm⟩ := hd
    have hpm : ¬ p ∣ m := by
      rintro ⟨j, rfl⟩
      exact hsq ⟨j, by rw [pow_two, mul_assoc, ← hm]⟩
    obtain ⟨P, hP⟩ := hK.exists_le_sylow
    have hc : Nat.card P = p := by
      simpa using card_sylow_of P 1 m (by rw [pow_one, hG, hm]) hpm
    have : K = (P : Subgroup G) := eq_of_le_of_card_ge hP (by rw [hn]; exact hc.le)
    rw [this]
    exact normal_of_unique p h P
  | n + 2, _, hd =>
    have h2 : p ^ 2 ∣ 6 := (pow_dvd_pow p (by omega)).trans hd
    have h3 := Nat.le_of_dvd (by norm_num) h2
    have : p ≤ 2 := by nlinarith
    have hp2 : p = 2 := le_antisymm this hp.two_le
    subst hp2
    exact absurd h2 (by decide)

theorem comm_of_small {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8)
    (h6 : Nat.card G ≠ 6) : ∀ a b : G, a * b = b * a := by
  have pos : 0 < Nat.card G := Nat.card_pos
  have cyc : ∀ q : ℕ, q.Prime → Nat.card G = q → ∀ a b : G, a * b = b * a := by
    intro q hq h a b
    have : Fact q.Prime := ⟨hq⟩
    have := isCyclic_of_prime_card h
    let _ := IsCyclic.commGroup (α := G)
    exact mul_comm a b
  intro a b
  have h1 : Nat.card G = 1 ∨ Nat.card G = 2 ∨ Nat.card G = 3 ∨ Nat.card G = 4 ∨
      Nat.card G = 5 ∨ Nat.card G = 7 := by omega
  rcases h1 with h | h | h | h | h | h
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    exact Subsingleton.elim _ _
  · exact cyc 2 Nat.prime_two h a b
  · exact cyc 3 Nat.prime_three h a b
  · have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ := IsPGroup.commGroupOfCardEqPrimeSq (p := 2) (G := G) (by rw [h]; rfl)
    exact mul_comm a b
  · exact cyc 5 (by norm_num) h a b
  · exact cyc 7 (by norm_num) h a b

/-- A finite group of order below 8 with every `n_p = 1` is abelian. -/
theorem comm_of_sylow_one {G : Type*} [Group G] [Finite G] (hG : Nat.card G < 8)
    (h : ∀ p : ℕ, p.Prime → Nat.card (Sylow p G) = 1) : ∀ a b : G, a * b = b * a := by
  by_cases h6 : Nat.card G = 6
  swap
  · exact comm_of_small hG h6
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [h6]; norm_num)
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [h6]; norm_num)
  have nx : (zpowers x).Normal := order_six_normal h6 2 (h 2 Nat.prime_two) _
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one]))
  have ny : (zpowers y).Normal := order_six_normal h6 3 (h 3 Nat.prime_three) _
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hy, pow_one]))
  have dis : Disjoint (zpowers x) (zpowers y) := by
    rw [disjoint_iff, ← card_eq_one]
    have d1 := card_dvd_of_le (inf_le_left : zpowers x ⊓ zpowers y ≤ zpowers x)
    have d2 := card_dvd_of_le (inf_le_right : zpowers x ⊓ zpowers y ≤ zpowers y)
    rw [Nat.card_zpowers, hx] at d1
    rw [Nat.card_zpowers, hy] at d2
    have := Nat.dvd_gcd d1 d2
    simpa using this
  have cxy : Commute x y :=
    commute_of_normal_of_disjoint _ _ nx ny dis x y (mem_zpowers x) (mem_zpowers y)
  have oxy : orderOf (x * y) = 6 := by
    rw [cxy.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  have : IsCyclic G := isCyclic_of_orderOf_eq_card (x * y) (by rw [oxy, h6])
  let _ := IsCyclic.commGroup (α := G)
  exact fun a b => mul_comm a b

/-- `x.grp.sylow.sylow-subgroups.03.solution` -/
theorem subgroups03 :
    (∀ (G : Type) [CommGroup G] [Finite G] (p : ℕ), p.Prime → Nat.card (Sylow p G) = 1) ∧
    (Nat.card (QuaternionGroup 2) = 8 ∧
      (∀ p : ℕ, p.Prime → Nat.card (Sylow p (QuaternionGroup 2)) = 1) ∧
      ¬ ∀ a b : QuaternionGroup 2, a * b = b * a) ∧
    (Nat.card (DihedralGroup 4) = 8 ∧
      (∀ p : ℕ, p.Prime → Nat.card (Sylow p (DihedralGroup 4)) = 1) ∧
      ¬ ∀ a b : DihedralGroup 4, a * b = b * a) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 →
      (∀ p : ℕ, p.Prime → Nat.card (Sylow p G) = 1) → ∀ a b : G, a * b = b * a) := by
  have q8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have d8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  refine ⟨fun G _ _ p hp => ?_, ⟨q8, fun p hp => ?_, by decide⟩,
    ⟨d8, fun p hp => ?_, by decide⟩, fun G _ _ h1 h2 => comm_of_sylow_one h1 h2⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact sylow_card_one_of_comm mul_comm p
  · have : Fact p.Prime := ⟨hp⟩
    exact all_primes_of_two_group 3 (by rw [q8]; norm_num) p
  · have : Fact p.Prime := ⟨hp⟩
    exact all_primes_of_two_group 3 (by rw [d8]; norm_num) p

/-- `x.grp.sylow.sylow-subgroups.04.solution` -/
theorem subgroups04 :
    (∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → (∀ x : G, ∃ k, orderOf x = p ^ k) →
      ∃ n, Nat.card G = p ^ n) ∧
    ((∀ x : Multiplicative (ZMod 2 × ZMod 2 × ZMod 2), orderOf x ∣ 4) ∧
      Nat.card (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)) = 8 ∧ ¬ 8 ∣ 4) ∧
    ((∀ x : DihedralGroup 4, orderOf x ∣ 4) ∧ Nat.card (DihedralGroup 4) = 8) ∧
    ((∀ x : QuaternionGroup 2, orderOf x ∣ 4) ∧ Nat.card (QuaternionGroup 2) = 8) ∧
    (∀ (G : Type) [Group G] [Finite G], (∀ x : G, orderOf x ∣ 4) → ¬ Nat.card G ∣ 4 →
      8 ≤ Nat.card G) := by
  have part : ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → (∀ x : G, ∃ k, orderOf x = p ^ k) →
      ∃ n, Nat.card G = p ^ n := by
    intro G _ _ p hp h
    have : Fact p.Prime := ⟨hp⟩
    refine IsPGroup.iff_card.1 fun x => ?_
    obtain ⟨k, hk⟩ := h x
    exact ⟨k, hk ▸ pow_orderOf_eq_one x⟩
  refine ⟨part, ⟨fun x => orderOf_dvd_of_pow_eq_one (by revert x; decide), ?_, by decide⟩,
    ⟨fun x => orderOf_dvd_of_pow_eq_one (by revert x; decide), ?_⟩,
    ⟨fun x => orderOf_dvd_of_pow_eq_one (by revert x; decide), ?_⟩, ?_⟩
  · rw [Nat.card_eq_fintype_card]; rfl
  · rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  · rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  · intro G _ _ h hn
    obtain ⟨n, hc⟩ := part G 2 Nat.prime_two fun x => by
      obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).1
        (show orderOf x ∣ 2 ^ 2 from h x)
      exact ⟨k, hk⟩
    by_contra hlt
    have : n < 3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
    exact hn (hc ▸ pow_dvd_pow 2 (Nat.le_of_lt_succ this))

/-! The hexagon -/

open DihedralGroup in
def V (i : ZMod 6) : Subgroup (DihedralGroup 6) where
  carrier := {x | x = 1 ∨ x = r 3 ∨ x = sr i ∨ x = sr (i + 3)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    have key : ∀ (i : ZMod 6) (a b : DihedralGroup 6),
        (a = 1 ∨ a = r 3 ∨ a = sr i ∨ a = sr (i + 3)) →
        (b = 1 ∨ b = r 3 ∨ b = sr i ∨ b = sr (i + 3)) →
        (a * b = 1 ∨ a * b = r 3 ∨ a * b = sr i ∨ a * b = sr (i + 3)) := by decide
    intro a b ha hb
    exact key i a b ha hb
  inv_mem' := by
    have key : ∀ (i : ZMod 6) (a : DihedralGroup 6),
        (a = 1 ∨ a = r 3 ∨ a = sr i ∨ a = sr (i + 3)) →
        (a⁻¹ = 1 ∨ a⁻¹ = r 3 ∨ a⁻¹ = sr i ∨ a⁻¹ = sr (i + 3)) := by decide
    intro a ha
    exact key i a ha

instance (i : ZMod 6) : DecidablePred (· ∈ V i) := fun x =>
  inferInstanceAs (Decidable (x = 1 ∨ x = .r 3 ∨ x = .sr i ∨ x = .sr (i + 3)))

theorem V_card : ∀ i : ZMod 6, Nat.card (V i) = 4 := by
  intro i
  have : ∀ i : ZMod 6, Fintype.card (V i) = 4 := by decide
  rw [Nat.card_eq_fintype_card, this]

set_option maxRecDepth 20000 in
open DihedralGroup in
/-- `x.grp.sylow.sylow-subgroups.05.solution` -/
theorem subgroups05 :
    (∀ P : Sylow 3 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) = zpowers (r 2)) ∧
    (zpowers (r 2 : DihedralGroup 6) : Set (DihedralGroup 6)) = {1, r 2, r 4} ∧
    Nat.card (Sylow 3 (DihedralGroup 6)) = 1 ∧
    (∀ H : Subgroup (DihedralGroup 6),
      (∃ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) = H) ↔
        H = V 0 ∨ H = V 1 ∨ H = V 2) ∧
    (∀ i, (V i : Set (DihedralGroup 6)) = {1, r 3, sr i, sr (i + 3)}) ∧
    Nat.card (Sylow 2 (DihedralGroup 6)) = 3 ∧
    (∀ j : ZMod 6, orderOf (sr j : DihedralGroup 6) = 2) ∧
    (orderOf (r 0 : DihedralGroup 6) = 1 ∧ orderOf (r 1 : DihedralGroup 6) = 6 ∧
      orderOf (r 2 : DihedralGroup 6) = 3 ∧ orderOf (r 3 : DihedralGroup 6) = 2 ∧
      orderOf (r 4 : DihedralGroup 6) = 3 ∧ orderOf (r 5 : DihedralGroup 6) = 6) ∧
    (∀ x : DihedralGroup 6, orderOf x ≠ 4) := by
  have d12 : Nat.card (DihedralGroup 6) = 12 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have o2 : orderOf (r 2 : DihedralGroup 6) = 3 := orderOf_eq_prime (by decide) (by decide)
  have s3 : ∀ P : Sylow 3 (DihedralGroup 6), Nat.card P = 3 := fun P => by
    simpa using card_sylow_of P 1 4 (by rw [d12]; norm_num) (by norm_num)
  have s2 : ∀ P : Sylow 2 (DihedralGroup 6), Nat.card P = 4 := fun P => by
    simpa using card_sylow_of P 2 3 (by rw [d12]; norm_num) (by norm_num)
  have c3 : (Finset.univ.filter fun x : DihedralGroup 6 => x ^ 3 = 1 ∧ x ≠ 1).card = 2 := by
    decide
  have n3 : Nat.card (Sylow 3 (DihedralGroup 6)) = 1 := by
    have := count_order_p (G := DihedralGroup 6) 3 s3
    omega
  have p3 : ∀ P : Sylow 3 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) = zpowers (r 2) := by
    intro P
    have hz : IsPGroup 3 (zpowers (r 2 : DihedralGroup 6)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, o2, pow_one])
    obtain ⟨Q, hQ⟩ := hz.exists_le_sylow
    have : Subsingleton (Sylow 3 (DihedralGroup 6)) := (Nat.card_eq_one_iff_unique.1 n3).1
    rw [Subsingleton.elim P Q]
    exact (eq_of_le_of_card_ge hQ (by rw [Nat.card_zpowers, o2]; exact (s3 Q).le)).symm
  have VP : ∀ i, IsPGroup 2 (V i) := fun i => IsPGroup.of_card (n := 2) (by rw [V_card]; rfl)
  have VS : ∀ i, ∃ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) = V i := by
    intro i
    obtain ⟨P, hP⟩ := (VP i).exists_le_sylow
    exact ⟨P, (eq_of_le_of_card_ge hP (by rw [V_card]; exact (s2 P).le)).symm⟩
  have conj : ∀ g : DihedralGroup 6, ∃ i : ZMod 6, (i = 0 ∨ i = 1 ∨ i = 2) ∧
      ∀ x, x ∈ V 0 → g * x * g⁻¹ ∈ V i := by decide
  have all : ∀ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) = V 0 ∨
      (P : Subgroup (DihedralGroup 6)) = V 1 ∨ (P : Subgroup (DihedralGroup 6)) = V 2 := by
    intro P
    obtain ⟨P0, h0⟩ := VS 0
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (DihedralGroup 6) P0 P
    obtain ⟨i, hi, hc⟩ := conj g
    have le : ((g • P0 : Sylow 2 (DihedralGroup 6)) : Subgroup (DihedralGroup 6)) ≤ V i := by
      intro y hy
      have hy' : y ∈ MulAut.conj g • (P0 : Subgroup (DihedralGroup 6)) := hy
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, h0] at hy'
      have := hc _ hy'
      simpa [MulAut.smul_def, mul_assoc] using this
    have e := eq_of_le_of_card_ge le (by rw [V_card]; exact (s2 _).ge)
    rcases hi with rfl | rfl | rfl
    exacts [Or.inl e, Or.inr (Or.inl e), Or.inr (Or.inr e)]
  have iff : ∀ H : Subgroup (DihedralGroup 6),
      (∃ P : Sylow 2 (DihedralGroup 6), (P : Subgroup (DihedralGroup 6)) = H) ↔
        H = V 0 ∨ H = V 1 ∨ H = V 2 := by
    intro H
    constructor
    · rintro ⟨P, rfl⟩; exact all P
    · rintro (rfl | rfl | rfl)
      exacts [VS 0, VS 1, VS 2]
  have n2 : Nat.card (Sylow 2 (DihedralGroup 6)) = 3 := by
    choose Q hQ using VS
    have ne : V 0 ≠ V 1 ∧ V 0 ≠ V 2 ∧ V 1 ≠ V 2 := by
      have k : (sr 0 : DihedralGroup 6) ∈ V 0 ∧ (sr 0 : DihedralGroup 6) ∉ V 1 ∧
        (sr 0 : DihedralGroup 6) ∉ V 2 ∧ (sr 1 : DihedralGroup 6) ∈ V 1 ∧
        (sr 1 : DihedralGroup 6) ∉ V 2 := by decide
      exact ⟨fun h => k.2.1 (h ▸ k.1), fun h => k.2.2.1 (h ▸ k.1),
        fun h => k.2.2.2.2 (h ▸ k.2.2.2.1)⟩
    have ne' : ∀ i j, V i ≠ V j → Q i ≠ Q j := fun i j h e => h (by rw [← hQ i, ← hQ j, e])
    have : (Set.univ : Set (Sylow 2 (DihedralGroup 6))) = {Q 0, Q 1, Q 2} := by
      ext P
      simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
      rcases all P with h | h | h
      · exact Or.inl (Sylow.ext (h.trans (hQ 0).symm))
      · exact Or.inr (Or.inl (Sylow.ext (h.trans (hQ 1).symm)))
      · exact Or.inr (Or.inr (Sylow.ext (h.trans (hQ 2).symm)))
    rw [← Set.ncard_univ, this, Set.ncard_insert_of_notMem, Set.ncard_pair (ne' _ _ ne.2.2)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨ne' _ _ ne.1, ne' _ _ ne.2.1⟩
  have e3 : (zpowers (r 2 : DihedralGroup 6) : Set (DihedralGroup 6)) = {1, r 2, r 4} := by
    ext x
    rw [SetLike.mem_coe,
      (isOfFinOrder_of_finite (r 2 : DihedralGroup 6)).mem_zpowers_iff_mem_range_orderOf,
      Finset.mem_image, o2]
    have k : ∀ x : DihedralGroup 6, (∃ a ∈ Finset.range 3, (r 2 : DihedralGroup 6) ^ a = x) ↔
        x = 1 ∨ x = r 2 ∨ x = r 4 := by decide
    exact k x
  have o4 : ∀ x : DihedralGroup 6, orderOf x ≠ 4 := by
    intro x h
    have := orderOf_dvd_natCard x
    rw [h, d12] at this
    have h4 : x ^ 4 = 1 := h ▸ pow_orderOf_eq_one x
    have k : ∀ x : DihedralGroup 6, x ^ 4 = 1 → x ^ 2 = 1 := by decide
    have := orderOf_dvd_of_pow_eq_one (k x h4)
    rw [h] at this
    exact absurd this (by decide)
  refine ⟨p3, e3, n3, iff, fun i => ?_, n2, fun j => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, o4⟩
  · ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rfl
  · exact DihedralGroup.orderOf_sr j
  all_goals rw [DihedralGroup.orderOf_r]; decide

/-- `x.grp.sylow.sylow-subgroups.06.solution` -/
theorem subgroups06 :
    (Nat.card (DihedralGroup 4) = 8 ∧ Nat.card (Sylow 2 (DihedralGroup 4)) = 1 ∧
      IsPGroup 2 (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)) ∧
      ¬ (zpowers (DihedralGroup.sr 0 : DihedralGroup 4)).Normal) ∧
    (∀ (G : Type) [Group G] [Finite G], Nat.card G < 8 → ∀ p : ℕ, p.Prime →
      Nat.card (Sylow p G) = 1 → ∀ K : Subgroup G, IsPGroup p K → K.Normal) := by
  have d8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨d8, all_primes_of_two_group 3 (by rw [d8]; norm_num) 2,
    (IsPGroup.of_card (p := 2) (n := 3) (by rw [d8]; norm_num)).to_subgroup _, fun hN => ?_⟩, ?_⟩
  · have h1 := hN.conj_mem _ (mem_zpowers (DihedralGroup.sr 0 : DihedralGroup 4))
      (DihedralGroup.r 1)
    rw [(isOfFinOrder_of_finite _).mem_zpowers_iff_mem_range_orderOf, DihedralGroup.orderOf_sr,
      Finset.mem_image] at h1
    exact absurd h1 (by decide)
  · intro G _ _ hG p hp h K hK
    have : Fact p.Prime := ⟨hp⟩
    by_cases h6 : Nat.card G = 6
    · exact order_six_normal h6 p h K hK
    · have c := comm_of_small hG h6
      exact ⟨fun x hx g => by rw [c g x, mul_inv_cancel_right]; exact hx⟩

/-- `x.grp.sylow.sylow-subgroups.07.solution` -/
theorem subgroups07 :
    (∃ Q : Sylow 2 (alternatingGroup (Fin 3)),
      ¬ ∃ P : Sylow 2 (Perm (Fin 3)), (P : Subgroup (Perm (Fin 3)))
        = (Q : Subgroup (alternatingGroup (Fin 3))).map (alternatingGroup (Fin 3)).subtype) ∧
    (∀ (G : Type) [Group G] [Finite G] (H : Subgroup G) (p : ℕ), p.Prime →
      (∀ P : Sylow p G, (P : Subgroup G) ≤ H) →
      Set.range (fun Q : Sylow p H => (Q : Subgroup H).map H.subtype)
        = Set.range (fun P : Sylow p G => (P : Subgroup G))) ∧
    (∃ Q : Sylow 2 (⊥ : Subgroup (Multiplicative (ZMod 2))),
      ¬ ∃ P : Sylow 2 (Multiplicative (ZMod 2)), (P : Subgroup (Multiplicative (ZMod 2)))
        = (Q : Subgroup (⊥ : Subgroup (Multiplicative (ZMod 2)))).map (Subgroup.subtype ⊥)) ∧
    (∀ (G : Type) [Group G], Nat.card G = 1 → ∀ (H : Subgroup G) (p : ℕ) (Q : Sylow p H),
      ∃ P : Sylow p G, (P : Subgroup G) = (Q : Subgroup H).map H.subtype) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 2
  · obtain ⟨Q⟩ : Nonempty (Sylow 2 (⊥ : Subgroup (Multiplicative (ZMod 2)))) := inferInstance
    refine ⟨Q, fun ⟨P, hP⟩ => ?_⟩
    have h2 : IsPGroup 2 (Multiplicative (ZMod 2)) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_eq_fintype_card]; rfl)
    have top : (P : Subgroup (Multiplicative (ZMod 2))) = ⊤ :=
      P.maximal_isPGroup.eq_of_le (h2.to_subgroup ⊤) le_top
    have mem : Multiplicative.ofAdd (1 : ZMod 2) ∈ (P : Subgroup (Multiplicative (ZMod 2))) := by
      rw [top]; trivial
    rw [hP] at mem
    obtain ⟨x, _, hx⟩ := mem
    have : (x : Multiplicative (ZMod 2)) = 1 := Subgroup.mem_bot.1 x.2
    exact absurd (this.symm.trans hx) (by decide)
  · intro G _ hG H p Q
    have : Subsingleton G := (Nat.card_eq_one_iff_unique.1 hG).1
    obtain ⟨P⟩ : Nonempty (Sylow p G) := Sylow.nonempty
    refine ⟨P, ?_⟩
    have : Subsingleton (Subgroup G) := ⟨fun A B => by
      ext x
      rw [Subsingleton.elim x 1]
      simp⟩
    exact Subsingleton.elim _ _
  · have ha : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
    have hs : Nat.card (Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]; rfl
    obtain ⟨Q⟩ : Nonempty (Sylow 2 (alternatingGroup (Fin 3))) := inferInstance
    refine ⟨Q, fun ⟨P, hP⟩ => ?_⟩
    have h1 : Nat.card Q = 1 := by
      simpa using card_sylow_of Q 0 3 (by rw [ha]; norm_num) (by norm_num)
    have h2 : Nat.card P = 2 := by
      simpa using card_sylow_of P 1 3 (by rw [hs]; norm_num) (by norm_num)
    change Nat.card (P : Subgroup (Perm (Fin 3))) = 2 at h2
    rw [hP, card_map_of_injective (alternatingGroup (Fin 3)).subtype_injective] at h2
    exact absurd (h1.symm.trans h2) (by decide)
  · intro G _ _ H p hp hH
    have : Fact p.Prime := ⟨hp⟩
    have part : ∀ Q : Sylow p H, ∃ P : Sylow p G,
        (P : Subgroup G) = (Q : Subgroup H).map H.subtype := by
      intro Q
      obtain ⟨P, hP⟩ := (Q.isPGroup.map H.subtype).exists_le_sylow
      refine ⟨P, ?_⟩
      have h1 : (Q : Subgroup H) ≤ (P : Subgroup G).subgroupOf H := fun x hx =>
        hP (mem_map_of_mem _ hx)
      have h2 : IsPGroup p ((P : Subgroup G).subgroupOf H) :=
        P.isPGroup.comap_of_injective _ H.subtype_injective
      have h3 := Q.maximal_isPGroup.eq_of_le h2 h1
      rw [h3, map_subgroupOf_eq_of_le (hH P)]
    ext K
    constructor
    · rintro ⟨Q, rfl⟩
      exact part Q
    · rintro ⟨P, rfl⟩
      refine ⟨P.subtype (hH P), ?_⟩
      show ((P : Subgroup G).subgroupOf H).map H.subtype = P
      exact map_subgroupOf_eq_of_le (hH P)

end Arche.Lessons.Sol.L5.C14
