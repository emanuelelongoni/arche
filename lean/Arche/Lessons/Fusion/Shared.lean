import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic

/-! The choice of a conjugate with a large normaliser, used in the proof of Alperin's fusion theorem
and in the proof that the fusion system of a finite group is saturated. -/

namespace Arche.Lessons.Fusion.Shared

open scoped Pointwise

variable {G : Type*} [Group G]

theorem mem_conj {A : Subgroup G} {g h : G} : h ∈ MulAut.conj g • A ↔ g⁻¹ * h * g ∈ A := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]; simp

/-- `gAg⁻¹ ≤ B`, expressed by elements. -/
theorem conj_le {A B : Subgroup G} {g : G} :
    MulAut.conj g • A ≤ B ↔ ∀ a ∈ A, g * a * g⁻¹ ∈ B := by
  constructor
  · intro h a ha; exact h (mem_conj.2 (by simpa [mul_assoc] using ha))
  · intro h b hb; simpa [mul_assoc] using h _ (mem_conj.1 hb)

theorem conj_one (A : Subgroup G) : MulAut.conj (1 : G) • A = A := by simp
theorem conj_conj (g h : G) (A : Subgroup G) :
    MulAut.conj g • MulAut.conj h • A = MulAut.conj (g * h) • A := by rw [map_mul, mul_smul]
theorem conj_mono {A B : Subgroup G} (h : A ≤ B) (g : G) : MulAut.conj g • A ≤ MulAut.conj g • B :=
  Subgroup.pointwise_smul_le_pointwise_smul_iff.2 h
theorem conj_normalizer {A : Subgroup G} {g : G} (h : g ∈ Subgroup.normalizer (A : Set G)) :
    MulAut.conj g • A = A := by
  ext x
  rw [mem_conj]
  simpa using (Subgroup.mem_normalizer_iff.1 (Subgroup.inv_mem _ h) x).symm
theorem mem_normalizer_of_conj {A : Subgroup G} {g : G} (h : MulAut.conj g • A = A) :
    g ∈ Subgroup.normalizer (A : Set G) := by
  refine Subgroup.mem_normalizer_iff.2 fun x => ?_
  conv_rhs => rw [← h, mem_conj]
  simp [mul_assoc]

/-- Sylow's theorem on containment: a `p`-subgroup can be moved into a given Sylow subgroup. -/
theorem exists_conj_mem {p : ℕ} [Fact p.Prime] [Finite G] (P : Sylow p G) {R : Subgroup G}
    (hR : IsPGroup p R) : ∃ x : G, ∀ r ∈ R, x * r * x⁻¹ ∈ P := by
  obtain ⟨S, hS⟩ := hR.exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G S P
  refine ⟨x, conj_le.1 ?_⟩
  have : MulAut.conj x • (S : Subgroup G) = P := by rw [← hx]; rfl
  rw [← this]; exact conj_mono hS x

/-- `N_P(Q)` is a Sylow `p`-subgroup of `N_G(Q)`. -/
def Full (p : ℕ) (P Q : Subgroup G) : Prop :=
  ∃ S : Sylow p (Subgroup.normalizer (Q : Set G)),
    (S : Subgroup (Subgroup.normalizer (Q : Set G))) = P.subgroupOf (Subgroup.normalizer (Q : Set G))

/-- Every `A ≤ P` is conjugate to a subgroup `C ≤ P` such that `N_P(C)` is a Sylow subgroup of
`N_G(C)`: move a Sylow subgroup of `N_G(A)` into `P`. -/
theorem exists_full {p : ℕ} [Fact p.Prime] [Finite G] (P : Sylow p G) {A : Subgroup G} (hA : A ≤ P) :
    ∃ x : G, MulAut.conj x • A ≤ P ∧ Full p P (MulAut.conj x • A) := by
  -- `S` is a Sylow subgroup of `N_G(A)` that contains `A`
  have hA' : IsPGroup p (A.subgroupOf (Subgroup.normalizer (A : Set G))) :=
    (P.isPGroup.to_le hA).comap_subtype
  obtain ⟨S, hS⟩ := hA'.exists_le_sylow
  let S' : Subgroup G := (S : Subgroup _).map (Subgroup.normalizer (A : Set G)).subtype
  have hAS : A ≤ S' := fun a ha => ⟨⟨a, Subgroup.le_normalizer ha⟩, hS ha, rfl⟩
  obtain ⟨x, hx⟩ := exists_conj_mem P (S.isPGroup.map (Subgroup.normalizer (A : Set G)).subtype)
  have hx' : MulAut.conj x • S' ≤ P := conj_le.2 hx
  refine ⟨x, (conj_mono hAS x).trans hx', ?_⟩
  let C := MulAut.conj x • A
  let M := Subgroup.normalizer (C : Set G)
  have hM : M = MulAut.conj x • Subgroup.normalizer (A : Set G) := by
    ext g
    rw [mem_conj]
    constructor
    · intro h
      apply mem_normalizer_of_conj
      have := conj_normalizer h
      rw [← conj_conj, ← conj_conj, this, conj_conj, inv_mul_cancel, conj_one]
    · intro h
      apply mem_normalizer_of_conj
      have := conj_normalizer h
      change MulAut.conj g • MulAut.conj x • A = MulAut.conj x • A
      conv_rhs => rw [← this]
      rw [conj_conj, conj_conj]; congr 2; group
  have cM : Nat.card M = Nat.card (Subgroup.normalizer (A : Set G)) := by
    rw [hM]; exact (Nat.card_congr (Subgroup.equivSMul _ _).toEquiv).symm
  -- `xSx⁻¹` is contained in `N_P(C)` and has the order of a Sylow subgroup of `N_G(C)`
  have hPM : IsPGroup p ((P : Subgroup G).subgroupOf M) := P.isPGroup.comap_subtype
  have le : MulAut.conj x • S' ≤ (P : Subgroup G) ⊓ M := by
    refine le_inf hx' ?_
    rw [hM]; exact conj_mono (Subgroup.map_subtype_le _) x
  have card : p ^ (Nat.card M).factorization p ≤ Nat.card ((P : Subgroup G).subgroupOf M) := by
    rw [cM, ← S.card_eq_multiplicity]
    calc Nat.card S = Nat.card S' :=
          (Nat.card_congr (Subgroup.equivMapOfInjective _ _ (Subgroup.subtype_injective _)).toEquiv)
      _ = Nat.card (MulAut.conj x • S' : Subgroup G) := Nat.card_congr (Subgroup.equivSMul _ _).toEquiv
      _ ≤ Nat.card ((P : Subgroup G) ⊓ M : Subgroup G) := Subgroup.card_le_of_le le
      _ = _ := by
        rw [← Subgroup.inf_subgroupOf_right]
        exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_right).toEquiv).symm
  obtain ⟨T, hT⟩ := hPM.exists_le_sylow
  refine ⟨T, (Subgroup.eq_of_le_of_card_ge hT ?_).symm⟩
  rw [T.card_eq_multiplicity]; exact card

/-- If `C` is as before, a `p`-subgroup `R` of `N_G(C)` can be moved into `N_P(C)` inside
`N_G(C)`. -/
theorem Full.conj_mem {p : ℕ} [Fact p.Prime] [Finite G] {P C R : Subgroup G} (h : Full p P C)
    (hR : IsPGroup p R) (l : R ≤ Subgroup.normalizer (C : Set G)) :
    ∃ z ∈ Subgroup.normalizer (C : Set G), ∀ r ∈ R, z * r * z⁻¹ ∈ P := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨z, hz⟩ := exists_conj_mem S (hR.comap_subtype (K := Subgroup.normalizer (C : Set G)))
  refine ⟨z, z.2, fun r hr => ?_⟩
  have := hz ⟨r, l hr⟩ hr
  rw [← SetLike.mem_coe, ← Sylow.coe_coe, SetLike.mem_coe, hS] at this
  exact this

end Arche.Lessons.Fusion.Shared
