import Arche.Lessons.IntegerMatrices.HyperbolicBases
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Fintype.Perm

/-! Step 1 of `grp.linear.gl4-f2-is-a8.proof`: `S_8` acts on the even subsets of eight points modulo
complements and preserves a quadratic form. A subset is written as its characteristic function
`Fin 8 → F2`; the symmetric difference is then the sum. -/

namespace Arche.Lessons.IntegerMatrices.EvenSubsets

open HyperbolicBases Equiv

/-- The number of elements of a subset. -/
def cnt (v : Fin 8 → F2) : ℕ := ∑ i, (v i).val

lemma cnt_cast (v : Fin 8 → F2) : (cnt v : F2) = ∑ i, v i := by
  simp [cnt]

/-- `|S + T| = |S| + |T| - 2 |S ∩ T|`. -/
lemma cnt_add (v w : Fin 8 → F2) : cnt (v + w) + 2 * cnt (v * w) = cnt v + cnt w := by
  have h : ∀ a b : F2, (a + b).val + 2 * (a * b).val = a.val + b.val := by decide
  simp only [cnt, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.mul_apply, h]

/-- The space of the subsets with an even number of elements. -/
def E : Submodule F2 (Fin 8 → F2) where
  carrier := {v | ∑ i, v i = 0}
  zero_mem' := by simp
  add_mem' := fun {v w} hv hw => by
    change ∑ i, (v i + w i) = 0
    rw [Finset.sum_add_distrib, show ∑ i, v i = 0 from hv, show ∑ i, w i = 0 from hw, add_zero]
  smul_mem' := fun c v hv => by
    change ∑ i, c * v i = 0
    rw [← Finset.mul_sum, show ∑ i, v i = 0 from hv, mul_zero]

lemma even (v : E) : ∃ a, cnt v.1 = 2 * a := by
  have h : ((cnt v.1 : ℕ) : F2) = 0 := by rw [cnt_cast]; exact v.2
  exact (ZMod.natCast_eq_zero_iff _ _).mp h

/-- The set of all eight points. -/
def all : E := ⟨fun _ => 1, by change ∑ _i : Fin 8, (1 : F2) = 0; decide⟩

/-- The subgroup of the empty set and the set of all points. -/
def N : Submodule F2 E := Submodule.span F2 {all}

/-- `V`: a subset and its complement give the same element. -/
abbrev V := E ⧸ N

lemma mem_N {v : E} : v ∈ N ↔ v = 0 ∨ v = all := by
  rw [N, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    rcases cases2 a with rfl | rfl
    · exact Or.inl (zero_smul _ _)
    · exact Or.inr (one_smul _ _)
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

/-- `|S| / 2` modulo `2`. -/
def half (v : Fin 8 → F2) : F2 := ((cnt v / 2 : ℕ) : F2)

/-- `q(S + T) = q(S) + q(T) + |S ∩ T|`. -/
lemma half_add (v w : E) : half (v.1 + w.1) = half v.1 + half w.1 + ∑ i, v.1 i * w.1 i := by
  obtain ⟨a, ha⟩ := even v
  obtain ⟨b, hb⟩ := even w
  obtain ⟨d, hd⟩ := even (v + w)
  have h := cnt_add v.1 w.1
  change cnt (v.1 + w.1) = 2 * d at hd
  have hc : ((cnt (v.1 * w.1) : ℕ) : F2) = ∑ i, v.1 i * w.1 i := cnt_cast _
  rw [half, half, half, ← hc, hd, ha, hb]
  simp only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  have h2 : d + cnt (v.1 * w.1) = a + b := by omega
  have h3 : (d : F2) + (cnt (v.1 * w.1) : F2) = a + b := by exact_mod_cast congrArg (Nat.cast (R := F2)) h2
  rw [← h3, add_assoc, two, add_zero]

/-- The complement gives the same value, because `(8 - |S|) / 2 = 4 - |S| / 2`. -/
lemma half_compl (v : E) : half (v + all).1 = half v.1 := by
  change half (v.1 + all.1) = _
  rw [half_add]
  have h1 : half all.1 = 0 := by decide
  have h2 : ∑ i, v.1 i * all.1 i = 0 := by
    have : ∀ i, v.1 i * all.1 i = v.1 i := fun i => mul_one _
    simp only [this]; exact v.2
  rw [h1, h2, add_zero, add_zero]

/-- The quadratic form on `V`. -/
def q : V → F2 := Quotient.lift (fun v : E => half v.1) fun v w h => by
  have h' : v - w ∈ N := (Submodule.quotientRel_def N).mp h
  rcases mem_N.mp h' with h0 | h1
  · rw [sub_eq_zero.mp h0]
  · have : v = w + all := by rw [← h1]; abel
    rw [this]; exact half_compl w

lemma q_mk (v : E) : q (Submodule.Quotient.mk v) = half v.1 := rfl

lemma β_mk (v w : E) :
    β q (Submodule.Quotient.mk v) (Submodule.Quotient.mk w) = ∑ i, v.1 i * w.1 i := by
  change half (v.1 + w.1) + half v.1 + half w.1 = _
  rw [half_add]
  linear_combination two (half v.1) + two (half w.1)

lemma isQ : IsQ q where
  zero := by change half (0 : Fin 8 → F2) = 0; decide
  add := fun u v w => by
    induction u using Submodule.Quotient.induction_on with | _ u =>
    induction v using Submodule.Quotient.induction_on with | _ v =>
    induction w using Submodule.Quotient.induction_on with | _ w =>
    rw [← Submodule.Quotient.mk_add, β_mk, β_mk, β_mk, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => add_mul _ _ _

/-- The subsets `1234, 1267, 1378` and `1235, 1268, 2378`; the points `1, …, 8` are `0, …, 7`. -/
def eS : Fin 3 → Fin 8 → F2 :=
  ![![1, 1, 1, 1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 1, 1, 0], ![1, 0, 1, 0, 0, 0, 1, 1]]
def fS : Fin 3 → Fin 8 → F2 :=
  ![![1, 1, 1, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 0, 1, 0, 1], ![0, 1, 1, 0, 0, 0, 1, 1]]

lemma eS_mem : ∀ i, eS i ∈ E := by
  have : ∀ i, ∑ j, eS i j = 0 := by decide +kernel
  exact this
lemma fS_mem : ∀ i, fS i ∈ E := by
  have : ∀ i, ∑ j, fS i j = 0 := by decide +kernel
  exact this

/-- All have four elements; `e_i ∩ f_i` has three elements and all other intersections have two. -/
lemma intersections : (∀ i, cnt (eS i) = 4) ∧ (∀ i, cnt (fS i) = 4) ∧
    (∀ i j, cnt (eS i * fS j) = if i = j then 3 else 2) ∧
    (∀ i j, i ≠ j → cnt (eS i * eS j) = 2) ∧ ∀ i j, i ≠ j → cnt (fS i * fS j) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma hb : HB q (fun i => (Submodule.Quotient.mk ⟨eS i, eS_mem i⟩ : V))
    (fun i => (Submodule.Quotient.mk ⟨fS i, fS_mem i⟩ : V)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := intersections
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [q_mk, half, h1]; rfl
  · rw [q_mk, half, h2]; rfl
  · rw [β_mk]; change ∑ a, (eS i * fS j) a = _
    rw [← cnt_cast, h3]; split_ifs <;> decide
  · by_cases h : i = j
    · subst h; exact β_self isQ _
    · rw [β_mk]; change ∑ a, (eS i * eS j) a = _
      rw [← cnt_cast, h4 i j h]; decide
  · by_cases h : i = j
    · subst h; exact β_self isQ _
    · rw [β_mk]; change ∑ a, (fS i * fS j) a = _
      rw [← cnt_cast, h5 i j h]; decide

instance : Finite V := Quotient.finite _

/-- `V` has the dimension `6`, that is, `64` elements. -/
lemma card_V : Nat.card V = 4 ^ 3 := by
  have hE : Nat.card E = 128 := by
    have h : ((Finset.univ : Finset (Fin 8 → F2)).filter fun v => ∑ i, v i = 0).card = 128 := by
      decide +kernel
    rw [← h, ← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => by simp [E])
  have hN : Nat.card N = 2 := by
    have h0 : all ≠ 0 := fun h => absurd (congrFun (congrArg Subtype.val h) 0) (by decide)
    rw [N, ← Nat.card_congr (LinearEquiv.toSpanNonzeroSingleton F2 E all h0).toEquiv, Nat.card_zmod]
  have h := Submodule.card_eq_card_quotient_mul_card N
  rw [hE, hN] at h
  have h' : 2 * Nat.card V = 128 := h.symm
  omega

/-! ### The action of the symmetric group -/

/-- A permutation carries a subset `S` to `σ S`. -/
def act (σ : Perm (Fin 8)) : E →ₗ[F2] E where
  toFun v := ⟨fun i => v.1 (σ⁻¹ i), by
    change ∑ i, v.1 (σ⁻¹ i) = 0
    rw [Equiv.sum_comp σ⁻¹ v.1]; exact v.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma act_apply (σ : Perm (Fin 8)) (v : E) (i : Fin 8) : (act σ v).1 (σ i) = v.1 i := by
  change v.1 (σ⁻¹ (σ i)) = v.1 i
  exact congrArg v.1 (σ.symm_apply_apply i)

lemma cnt_act (σ : Perm (Fin 8)) (v : E) : cnt (act σ v).1 = cnt v.1 :=
  Equiv.sum_comp σ⁻¹ fun i => (v.1 i).val

lemma act_N (σ : Perm (Fin 8)) : N ≤ N.comap (act σ) := by
  intro v hv
  rcases mem_N.mp hv with rfl | rfl
  · exact zero_mem _
  · exact mem_N.mpr (Or.inr rfl)

/-- The action on `V`. -/
def ρ : Perm (Fin 8) →* Module.End F2 V where
  toFun σ := N.mapQ N (act σ) (act_N σ)
  map_one' := by
    apply LinearMap.ext; intro v
    induction v using Submodule.Quotient.induction_on with | _ v => rfl
  map_mul' σ τ := by
    apply LinearMap.ext; intro v
    induction v using Submodule.Quotient.induction_on with | _ v => rfl

lemma ρ_mk (σ : Perm (Fin 8)) (v : E) :
    ρ σ (Submodule.Quotient.mk v) = Submodule.Quotient.mk (act σ v) := rfl

/-- Permutations preserve `q`. -/
lemma ρ_q (σ : Perm (Fin 8)) (v : V) : q (ρ σ v) = q v := by
  induction v using Submodule.Quotient.induction_on with | _ v =>
  rw [ρ_mk, q_mk, q_mk, half, half, cnt_act]

/-- If a permutation acts trivially, it maps each `{i, j}` to itself, because the complement has six
elements. So it is the identity. -/
lemma ρ_faithful {σ : Perm (Fin 8)} (h : ρ σ = 1) : σ = 1 := by
  have pair : ∀ i j, i ≠ j → σ i = i ∨ σ i = j := by
    intro i j hij
    let p : E := ⟨fun a => if a = i ∨ a = j then 1 else 0, by
      have : ∀ i j : Fin 8, i ≠ j → ∑ a, (if a = i ∨ a = j then 1 else 0 : F2) = 0 := by decide +kernel
      exact this i j hij⟩
    have hp : cnt p.1 = 2 := by
      have : ∀ i j : Fin 8, i ≠ j → cnt (fun a => if a = i ∨ a = j then 1 else 0) = 2 := by
        decide +kernel
      exact this i j hij
    have hp6 : cnt (p + all).1 = 6 := by
      have : ∀ i j : Fin 8, i ≠ j → cnt ((fun a => if a = i ∨ a = j then 1 else 0) + fun _ => 1) = 6 := by
        decide +kernel
      exact this i j hij
    have h1 : (Submodule.Quotient.mk (act σ p) : V) = Submodule.Quotient.mk p := by
      rw [← ρ_mk, h]; rfl
    have h2 : act σ p = p := by
      rcases mem_N.mp ((Submodule.Quotient.eq N).mp h1) with h3 | h3
      · exact sub_eq_zero.mp h3
      · have h4 : act σ p = p + all := by rw [← h3]; abel
        have h5 := cnt_act σ p
        rw [h4, hp6, hp] at h5; omega
    have h6 := act_apply σ p i
    rw [h2] at h6
    have h7 : p.1 i = 1 := by simp [p]
    rw [h7] at h6
    by_contra hno
    have h8 : p.1 (σ i) = 0 := by simp only [p]; rw [ite_eq_right hno]
    rw [h8] at h6; exact absurd h6 (by decide)
  ext i
  obtain ⟨j, k, h1, h2, h3⟩ : ∃ j k : Fin 8, i ≠ j ∧ i ≠ k ∧ j ≠ k := by revert i; decide
  rcases pair i j h1 with h | h
  · rw [h]; rfl
  · rcases pair i k h2 with h' | h'
    · rw [h']; rfl
    · exact absurd (h.symm.trans h') h3

/-- **Step 1.** `S_8` is isomorphic to a subgroup of `O`. -/
def toO : Perm (Fin 8) →* O q := (MonoidHom.toHomUnits ρ).codRestrict (O q) fun σ v => ρ_q σ v

lemma toO_injective : Function.Injective toO := by
  rw [injective_iff_map_eq_one]
  intro σ h
  exact ρ_faithful (congrArg (fun g : O q => g.1.1) h)

/-- By step 3 it is all of `O`. -/
lemma toO_bijective : Function.Bijective toO := by
  have : Finite (O q) := by
    have : Finite (Module.End F2 V) := Finite.of_injective _ DFunLike.coe_injective
    infer_instance
  refine (Nat.bijective_iff_injective_and_card _).mpr ⟨toO_injective, ?_⟩
  have h1 : Nat.card (Perm (Fin 8)) = 40320 := by rw [Nat.card_perm, Nat.card_fin]; decide
  exact le_antisymm (Nat.card_le_card_of_injective _ toO_injective) (h1 ▸ card_O isQ hb card_V)

end Arche.Lessons.IntegerMatrices.EvenSubsets
