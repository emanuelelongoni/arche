import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! Repair a projection by the average of its errors. -/

namespace Arche.Lessons.Repairs.Projection

open Module

section General

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- The error `c(g) = g p g⁻¹ - p`. -/
def c (ρ : G →* End K V) (p : End K V) (g : G) : End K V := ρ g * p * ρ g⁻¹ - p

variable (ρ : G →* End K V) (W : Submodule K V) (p : End K V)

lemma act_mem (hW : ∀ g, W.map (ρ g) = W) (g : G) {w : V} (hw : w ∈ W) : ρ g w ∈ W :=
  hW g ▸ Submodule.mem_map_of_mem hw

lemma act_inv (g : G) (v : V) : ρ g (ρ g⁻¹ v) = v := by
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

/-- Step 1, part (a). -/
lemma step1 (hW : ∀ g, W.map (ρ g) = W) (hp : ∀ v, p v ∈ W) (hpW : ∀ w ∈ W, p w = w) (g : G) :
    (∀ v, c ρ p g v ∈ W) ∧ ∀ w ∈ W, c ρ p g w = 0 := by
  constructor
  · intro v
    exact W.sub_mem (act_mem ρ W hW g (hp _)) (hp v)
  · intro w hw
    change ρ g (p (ρ g⁻¹ w)) - p w = 0
    rw [hpW _ (act_mem ρ W hW g⁻¹ hw), act_inv, hpW w hw, sub_self]

/-- Step 2, part (b). -/
lemma step2 (g h : G) : c ρ p (g * h) = c ρ p g + ρ g * c ρ p h * ρ g⁻¹ := by
  have e : ρ g * c ρ p h * ρ g⁻¹ = ρ g * ρ h * p * (ρ h⁻¹ * ρ g⁻¹) - ρ g * p * ρ g⁻¹ := by
    simp only [c, mul_sub, sub_mul, mul_assoc]
  rw [e, c, c, mul_inv_rev, map_mul, map_mul]
  abel

/-- The repair: the sum of the errors, divided by the order of the group. -/
noncomputable def m [Fintype G] : End K V := (Fintype.card G : K)⁻¹ • ∑ h, c ρ p h

/-- Step 3, the sum of the equations (b) over all `h`. -/
lemma step3_sum [Fintype G] (hG : (Fintype.card G : K) ≠ 0) (g : G) :
    c ρ p g = m ρ p - ρ g * m ρ p * ρ g⁻¹ := by
  have hm : (Fintype.card G : K) • m ρ p = ∑ h, c ρ p h := smul_inv_smul₀ hG _
  have hs : (Fintype.card G : K) • m ρ p =
      (Fintype.card G : K) • c ρ p g + (Fintype.card G : K) • (ρ g * m ρ p * ρ g⁻¹) := by
    calc (Fintype.card G : K) • m ρ p = ∑ h, c ρ p (g * h) := by
          rw [hm]; exact (Equiv.sum_comp (Equiv.mulLeft g) (c ρ p)).symm
      _ = ∑ h, (c ρ p g + ρ g * c ρ p h * ρ g⁻¹) := Finset.sum_congr rfl fun h _ => step2 ρ p g h
      _ = (Fintype.card G : K) • c ρ p g + ρ g * (∑ h, c ρ p h) * ρ g⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.mul_sum,
            Finset.sum_mul, Nat.cast_smul_eq_nsmul]
      _ = _ := by rw [← hm, mul_smul_comm, smul_mul_assoc]
  rw [← smul_add] at hs
  exact eq_sub_of_add_eq (smul_right_injective _ hG hs).symm

/-- Step 3: `p + m` commutes with `G`, and `m` has the two properties of the errors. -/
lemma step3 [Fintype G] (hG : (Fintype.card G : K) ≠ 0) (hW : ∀ g, W.map (ρ g) = W)
    (hp : ∀ v, p v ∈ W) (hpW : ∀ w ∈ W, p w = w) :
    (∀ g, ρ g * (p + m ρ p) * ρ g⁻¹ = p + m ρ p) ∧ (∀ g, Commute (p + m ρ p) (ρ g)) ∧
      (∀ v, m ρ p v ∈ W) ∧ ∀ w ∈ W, m ρ p w = 0 := by
  have conj (g : G) : ρ g * (p + m ρ p) * ρ g⁻¹ = p + m ρ p := by
    have h1 : ρ g * (p + m ρ p) * ρ g⁻¹ = p + c ρ p g + ρ g * m ρ p * ρ g⁻¹ := by
      rw [c, mul_add, add_mul]; abel
    rw [h1, step3_sum ρ p hG g]; abel
  refine ⟨conj, fun g => ?_, fun v => ?_, fun w hw => ?_⟩
  · have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    change _ * _ = _ * _
    conv_lhs => rw [← conj g]
    rw [mul_assoc, h, mul_one]
  · rw [m, LinearMap.smul_apply, LinearMap.sum_apply]
    exact W.smul_mem _ (W.sum_mem fun h _ => (step1 ρ W p hW hp hpW h).1 v)
  · rw [m, LinearMap.smul_apply, LinearMap.sum_apply,
      Finset.sum_eq_zero fun h _ => (step1 ρ W p hW hp hpW h).2 w hw, smul_zero]

/-- Step 4: the kernel of a map `q` into `W` that is the identity on `W` and commutes with `G` is
a complement of `W` that every element of `G` maps to itself. -/
lemma step4 (q : End K V) (hq : ∀ v, q v ∈ W) (hqW : ∀ w ∈ W, q w = w)
    (hc : ∀ g, Commute q (ρ g)) :
    IsCompl W (LinearMap.ker q) ∧ ∀ g, (LinearMap.ker q).map (ρ g) = LinearMap.ker q := by
  have sub (g : G) {v : V} (hv : v ∈ LinearMap.ker q) : ρ g v ∈ LinearMap.ker q := by
    have h : q (ρ g v) = ρ g (q v) := LinearMap.congr_fun (hc g) v
    rw [LinearMap.mem_ker, h, LinearMap.mem_ker.mp hv, map_zero]
  refine ⟨⟨?_, ?_⟩, fun g => le_antisymm ?_ fun v hv => ?_⟩
  · rw [Submodule.disjoint_def]
    intro w hw hk
    rw [← hqW w hw, LinearMap.mem_ker.mp hk]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    refine Submodule.mem_sup.mpr ⟨q v, hq v, v - q v, ?_, by abel⟩
    rw [LinearMap.mem_ker, map_sub, hqW _ (hq v), sub_self]
  · rintro _ ⟨v, hv, rfl⟩
    exact sub g hv
  · exact ⟨ρ g⁻¹ v, sub g⁻¹ hv, act_inv ρ g v⟩

end General

section Example

variable (K : Type*) [Field K]

/-- The vector `e₁` of `K²`. -/
def e₁ : K × K := (1, 0)
/-- The vector `e₂` of `K²`. -/
def e₂ : K × K := (0, 1)

/-- The map with `e₁ ↦ e₁` and `e₂ ↦ e₁ + e₂`. -/
def g : (K × K) ≃ₗ[K] (K × K) where
  toFun v := (v.1 + v.2, v.2)
  invFun v := (v.1 - v.2, v.2)
  map_add' v w := by ext <;> simp; ring
  map_smul' a v := by ext <;> simp; ring
  left_inv v := by ext <;> simp
  right_inv v := by ext <;> simp

/-- The projection with `e₁ ↦ e₁` and `e₂ ↦ 0`. -/
def p₀ : End K (K × K) where
  toFun v := (v.1, 0)
  map_add' v w := by ext <;> simp
  map_smul' a v := by ext <;> simp

/-- The action of the linear automorphisms in a group `G` on the space. -/
def act (G : Subgroup ((K × K) ≃ₗ[K] (K × K))) : G →* End K (K × K) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp G.subtype

lemma act_apply (G : Subgroup ((K × K) ≃ₗ[K] (K × K))) (x : G) (v : K × K) :
    act K G x v = (x : (K × K) ≃ₗ[K] (K × K)) v := rfl

lemma values : g K (e₁ K) = e₁ K ∧ g K (e₂ K) = e₁ K + e₂ K ∧
    p₀ K (e₁ K) = e₁ K ∧ p₀ K (e₂ K) = 0 := by
  simp [g, p₀, e₁, e₂]

lemma two_eq_zero (hK : Nat.card K = 2) : (2 : K) = 0 := by
  have : Finite K := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite K
  have h := Nat.cast_card_eq_zero K
  rw [← Nat.card_eq_fintype_card, hK] at h
  exact_mod_cast h

/-- With two scalars, `1` and `g` form a group. -/
lemma g_sq (h2 : (2 : K) = 0) : g K * g K = 1 := by
  apply LinearEquiv.ext
  intro v
  change ((v.1 + v.2) + v.2, v.2) = v
  ext
  · change v.1 + v.2 + v.2 = v.1
    linear_combination v.2 * h2
  · rfl

lemma g_ne_one : g K ≠ 1 := by
  intro h
  have := congrArg Prod.fst (LinearEquiv.congr_fun h (e₂ K))
  simp [g, e₂] at this

/-- Step 5, part (d). For a group `G` that consists of `1` and `g`, no linear map `m` into the line
`W` of `e₁` that is `0` on `W` makes `p + m` commute with `g`. -/
lemma step5 (h2 : (2 : K) = 0) (G : Subgroup ((K × K) ≃ₗ[K] (K × K))) (γ : G) (hγ : γ.1 = g K)
    (m : End K (K × K)) (hm : ∀ v, m v ∈ Submodule.span K {e₁ K})
    (hmW : ∀ w ∈ Submodule.span K {e₁ K}, m w = 0) :
    ¬Commute (p₀ K + m) (act K G γ) := by
  intro hcomm
  have hinv : γ⁻¹ = γ := by
    rw [inv_eq_iff_mul_eq_one]
    exact Subtype.ext (by simpa [hγ] using g_sq K h2)
  have hγv (v) : act K G γ v = g K v := by rw [act_apply, hγ]
  obtain ⟨g1, g2, p1, p2⟩ := values K
  have m1 : m (e₁ K) = 0 := hmW _ (Submodule.mem_span_singleton_self _)
  obtain ⟨l, hl⟩ := Submodule.mem_span_singleton.mp (hm (e₂ K))
  -- `g m g⁻¹` and `m` agree on the two basis vectors
  have b2 : (act K G γ * m * act K G γ⁻¹) (e₂ K) = m (e₂ K) := by
    rw [hinv]
    simp only [mul_apply_eq_comp, hγv]
    rw [g2, map_add, m1, zero_add, ← hl, map_smul, g1]
  have b1 : (act K G γ * m * act K G γ⁻¹) (e₁ K) = m (e₁ K) := by
    rw [hinv]
    simp only [mul_apply_eq_comp, hγv]
    rw [g1, m1, map_zero]
  have hconj : act K G γ * m * act K G γ⁻¹ = m := by
    apply LinearMap.ext
    intro v
    have hv : v = v.1 • e₁ K + v.2 • e₂ K := by ext <;> simp [e₁, e₂]
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, b1, b2]
  have hfix : act K G γ * (p₀ K + m) * act K G γ⁻¹ = p₀ K + m := by
    rw [← hcomm.eq, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have hc : c (act K G) (p₀ K) γ = m - act K G γ * m * act K G γ⁻¹ := by
    rw [mul_add, add_mul] at hfix
    rw [c, sub_eq_sub_iff_add_eq_add, hfix, add_comm]
  have h0 : c (act K G) (p₀ K) γ (e₂ K) = 0 := by rw [hc, hconj, sub_self]; rfl
  have h1 : c (act K G) (p₀ K) γ (e₂ K) = e₁ K := by
    rw [c, hinv]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hγv]
    rw [g2, map_add, p1, p2, add_zero, g1, sub_zero]
  have := congrArg Prod.fst (h1.symm.trans h0)
  simp [e₁] at this

/-- The example satisfies the hypotheses of the problem, except that `|G| = 2` is `0` in `K`. -/
lemma example_data (h2 : (2 : K) = 0) :
    (∀ x, x ∈ Subgroup.zpowers (g K) ↔ x = 1 ∨ x = g K) ∧
    Nat.card (Subgroup.zpowers (g K)) = 2 ∧
    (∀ x, (Submodule.span K {e₁ K}).map (act K (Subgroup.zpowers (g K)) x) =
      Submodule.span K {e₁ K}) ∧
    (∀ v, p₀ K v ∈ Submodule.span K {e₁ K}) ∧ ∀ w ∈ Submodule.span K {e₁ K}, p₀ K w = w := by
  have ho : orderOf (g K) = 2 := orderOf_eq_prime (by rw [sq, g_sq K h2]) (g_ne_one K)
  have hmem (x) : x ∈ Subgroup.zpowers (g K) ↔ x = 1 ∨ x = g K := by
    constructor
    · rintro ⟨n, rfl⟩
      have hs : (g K) ^ (2 : ℤ) = 1 := by rw [zpow_two, g_sq K h2]
      rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
      · left; simp [zpow_mul, hs]
      · right; simp [zpow_add, zpow_mul, hs]
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.mem_zpowers _
  refine ⟨hmem, by rw [Nat.card_zpowers, ho], fun x => ?_, fun v => ?_, fun w hw => ?_⟩
  · rw [Submodule.map_span, Set.image_singleton, act_apply]
    rcases (hmem x.1).mp x.2 with h | h <;> rw [h]
    · rfl
    · rw [(values K).1]
  · exact Submodule.mem_span_singleton.mpr ⟨v.1, by simp [p₀, e₁]⟩
  · obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [map_smul, (values K).2.2.1]

end Example

/-- `x.grp.repairs.projection.solution`, parts (a) to (c). -/
theorem projection {K G V : Type*} [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V]
    (ρ : G →* End K V) (W : Submodule K V) (p : End K V) (hW : ∀ g, W.map (ρ g) = W)
    (hp : ∀ v, p v ∈ W) (hpW : ∀ w ∈ W, p w = w) :
    (∀ g, (∀ v, c ρ p g v ∈ W) ∧ ∀ w ∈ W, c ρ p g w = 0) ∧
    (∀ g h, c ρ p (g * h) = c ρ p g + ρ g * c ρ p h * ρ g⁻¹) ∧
    ((Fintype.card G : K) ≠ 0 →
      (∀ v, m ρ p v ∈ W) ∧ (∀ w ∈ W, m ρ p w = 0) ∧ (∀ g, Commute (p + m ρ p) (ρ g)) ∧
      IsCompl W (LinearMap.ker (p + m ρ p)) ∧
      ∀ g, (LinearMap.ker (p + m ρ p)).map (ρ g) = LinearMap.ker (p + m ρ p)) := by
  refine ⟨step1 ρ W p hW hp hpW, step2 ρ p, fun hG => ?_⟩
  obtain ⟨-, hc, h1, h2⟩ := step3 ρ W p hG hW hp hpW
  exact ⟨h1, h2, hc, step4 ρ W (p + m ρ p) (fun v => W.add_mem (hp v) (h1 v))
    (fun w hw => by rw [LinearMap.add_apply, hpW w hw, h2 w hw, add_zero]) hc⟩

/-- `x.grp.repairs.projection.solution`, all parts; part (d) is over any field with two elements. -/
theorem solution.{u, v, w, x} :
    (∀ {K : Type u} {G : Type v} {V : Type w} [Field K] [Group G] [Fintype G]
      [AddCommGroup V] [Module K V] (ρ : G →* End K V) (W : Submodule K V) (p : End K V), (∀ g, W.map (ρ g) = W) →
      (∀ v, p v ∈ W) → (∀ w ∈ W, p w = w) →
      (∀ g, (∀ v, c ρ p g v ∈ W) ∧ ∀ w ∈ W, c ρ p g w = 0) ∧
      (∀ g h, c ρ p (g * h) = c ρ p g + ρ g * c ρ p h * ρ g⁻¹) ∧
      ((Fintype.card G : K) ≠ 0 →
        (∀ v, m ρ p v ∈ W) ∧ (∀ w ∈ W, m ρ p w = 0) ∧ (∀ g, Commute (p + m ρ p) (ρ g)) ∧
        IsCompl W (LinearMap.ker (p + m ρ p)) ∧
        ∀ g, (LinearMap.ker (p + m ρ p)).map (ρ g) = LinearMap.ker (p + m ρ p))) ∧
    (∀ (K : Type x) [Field K], Nat.card K = 2 →
      (∀ x, x ∈ Subgroup.zpowers (g K) ↔ x = 1 ∨ x = g K) ∧
      (Nat.card (Subgroup.zpowers (g K)) : K) = 0 ∧
      (g K (e₁ K) = e₁ K ∧ g K (e₂ K) = e₁ K + e₂ K ∧ p₀ K (e₁ K) = e₁ K ∧ p₀ K (e₂ K) = 0) ∧
      (∀ x, (Submodule.span K {e₁ K}).map (act K (Subgroup.zpowers (g K)) x) =
        Submodule.span K {e₁ K}) ∧
      (∀ v, p₀ K v ∈ Submodule.span K {e₁ K}) ∧ (∀ w ∈ Submodule.span K {e₁ K}, p₀ K w = w) ∧
      ¬∃ m : End K (K × K), (∀ v, m v ∈ Submodule.span K {e₁ K}) ∧
        (∀ w ∈ Submodule.span K {e₁ K}, m w = 0) ∧
        Commute (p₀ K + m) (act K (Subgroup.zpowers (g K)) ⟨g K, Subgroup.mem_zpowers _⟩)) := by
  refine ⟨fun ρ W p => projection ρ W p, fun K _ hK => ?_⟩
  have h2 := two_eq_zero K hK
  obtain ⟨h, hcard, h6, h7, h8⟩ := example_data K h2
  refine ⟨h, by rw [hcard]; exact_mod_cast h2, values K, h6, h7, h8, ?_⟩
  rintro ⟨m, h3, h4, h5⟩
  exact step5 K h2 _ _ rfl m h3 h4 h5

end Arche.Lessons.Repairs.Projection
