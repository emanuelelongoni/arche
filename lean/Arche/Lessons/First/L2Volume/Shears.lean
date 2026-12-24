import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic

/-! A function of `n` vectors that obeys stretching and sliding is a multiple of the determinant. -/

namespace Arche.Lessons.First.L2Volume.Shears
open Function Equiv Module
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

/-- (a) Stretching one argument by `c` multiplies the value by `c`. -/
def Stretching (E : (Fin n → V) → K) : Prop :=
  ∀ (v : Fin n → V) (i : Fin n) (c : K), E (update v i (c • v i)) = c * E v

/-- (b) Adding a multiple of one argument to another one does not change the value. -/
def Sliding (E : (Fin n → V) → K) : Prop :=
  ∀ (v : Fin n → V) (i j : Fin n) (c : K), i ≠ j → E (update v i (v i + c • v j)) = E v

/-- A good map satisfies (a) and (b). Nothing is said about sums. -/
structure Good (E : (Fin n → V) → K) : Prop where
  stretch : Stretching E
  slide : Sliding E

variable {E : (Fin n → V) → K}

/-- Slides add the terms of a combination of the other arguments one after another. -/
lemma Good.combination (hE : Good E) (v : Fin n → V) (i : Fin n) (c : Fin n → K)
    (S : Finset (Fin n)) (hi : i ∉ S) :
    E (update v i (v i + ∑ j ∈ S, c j • v j)) = E v := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    have hij : i ≠ j := fun h => hi (h ▸ Finset.mem_insert_self _ _)
    have h := hE.slide (update v i (v i + ∑ j ∈ S, c j • v j)) i j (c j) hij
    rw [update_self, update_of_ne hij.symm, update_idem,
      ih fun h => hi (Finset.mem_insert_of_mem h)] at h
    rw [Finset.sum_insert hj, add_comm (c j • v j), ← add_assoc]
    exact h

/-- Step 1. A good map is `0` at every dependent list. -/
lemma Good.dependent (hE : Good E) (v : Fin n → V) (hv : ¬ LinearIndependent K v) : E v = 0 := by
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hv
  have gone : v i + ∑ j ∈ Finset.univ.erase i, ((g i)⁻¹ * g j) • v j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hg
    have := congrArg ((g i)⁻¹ • ·) hg
    simpa [smul_add, smul_smul, Finset.smul_sum, inv_mul_cancel₀ hi] using this
  have h := hE.combination v i (fun j => (g i)⁻¹ * g j) _ (Finset.notMem_erase i Finset.univ)
  rw [gone] at h
  have z := hE.stretch (update v i 0) i 0
  rw [update_self, update_idem, smul_zero, zero_mul] at z
  exact h.symm.trans z

/-- Step 2. A good map changes its sign when two arguments are exchanged. -/
lemma Good.exchange (hE : Good E) (v : Fin n → V) (i j : Fin n) (hij : i ≠ j) :
    E (v ∘ swap i j) = -E v := by
  let u₁ := update v i (v i + (1 : K) • v j)
  let u₂ := update u₁ j (u₁ j + (-1 : K) • u₁ i)
  let u₃ := update u₂ i (u₂ i + (1 : K) • u₂ j)
  have h₁ : E u₁ = E v := hE.slide v i j 1 hij
  have h₂ : E u₂ = E u₁ := hE.slide u₁ j i (-1) hij.symm
  have h₃ : E u₃ = E u₂ := hE.slide u₂ i j 1 hij
  have last : u₃ = update (v ∘ swap i j) j ((-1 : K) • (v ∘ swap i j) j) := by
    funext x
    by_cases hj : x = j
    · subst hj
      simp [u₃, u₂, u₁, hij, hij.symm]
    · by_cases hi : x = i
      · subst hi
        simp [u₃, u₂, u₁, hij, hij.symm]
      · simp [u₃, u₂, u₁, hi, hj, swap_apply_of_ne_of_ne]
  have h₄ := hE.stretch (v ∘ swap i j) j (-1)
  rw [← last, h₃, h₂, h₁] at h₄
  rw [h₄]; ring

/-- Slides add multiples of the argument at the place `i` to all other arguments. -/
lemma Good.clear (hE : Good E) (u : Fin n → V) (i : Fin n) (c : Fin n → K) (hc : c i = 0) :
    E (fun s => u s + c s • u i) = E u := by
  have key (S : Finset (Fin n)) : E (fun s => u s + (if s ∈ S then c s else 0) • u i) = E u := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      by_cases hij : j = i
      · subst hij
        rw [← ih]
        congr 1
        funext s
        by_cases hs : s = j
        · subst hs; simp [hc]
        · simp [hs]
      · rw [← ih]
        refine Eq.trans ?_ (hE.slide _ j i (c j) hij)
        congr 1
        funext s
        by_cases hs : s = j
        · subst hs; simp [hj, hc]
        · simp [hs]
  simpa using key Finset.univ

/-- (a) takes out the factors `d r`. -/
lemma Good.factors (hE : Good E) (b : Fin n → V) (d : Fin n → K) :
    E (fun r => d r • b r) = (∏ r, d r) * E b := by
  have key (S : Finset (Fin n)) :
      E (fun r => (if r ∈ S then d r else 1) • b r) = (∏ r ∈ S, d r) * E b := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, mul_assoc, ← ih, ← hE.stretch _ j (d j)]
      congr 1
      funext s
      by_cases hs : s = j
      · subst hs; simp [hj]
      · simp [hs]
  simpa using key Finset.univ

/-- The count in step 3: one of the vectors at the places `i, …, n` has a coordinate at `b i`. -/
lemma pivot (b : Basis (Fin n) K V) (w : Fin n → V) (hw : LinearIndependent K w) (i : Fin n)
    (h : ∀ r < i, ∀ t, t ≠ r → b.repr (w t) r = 0) : ∃ t, i ≤ t ∧ b.repr (w t) i ≠ 0 := by
  classical
  by_contra! none
  have inside : Set.range (fun t : Set.Ici i => w t) ≤ Submodule.span K (b '' Set.Ioi i) := by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    rw [SetLike.mem_coe, b.mem_span_image]
    intro r hr
    by_contra hri
    rcases lt_or_eq_of_le (not_lt.mp fun h => hri (Set.mem_Ioi.mpr h)) with hlt | rfl
    · exact Finsupp.mem_support_iff.mp hr (h r hlt t (ne_of_gt (lt_of_lt_of_le hlt ht)))
    · exact Finsupp.mem_support_iff.mp hr (none t ht)
  have few := linearIndependent_le_span' _ (hw.comp _ Subtype.val_injective) _ inside
  have card : Fintype.card (b '' Set.Ioi i) = n - 1 - i := by
    rw [Set.card_image_of_injective _ b.injective]; simp
  rw [card, Cardinal.mk_fintype, Nat.cast_le] at few
  have : Fintype.card (Set.Ici i) = n - i := by simp
  simp only [Set.mem_Ici, Fintype.card_subtype] at few this
  have := i.isLt
  omega

/-- The elimination of step 3 after `m` rounds. -/
lemma Good.rounds (hE : Good E) (b : Basis (Fin n) K V) (v : Fin n → V)
    (hv : LinearIndependent K v) (m : ℕ) (hm : m ≤ n) :
    ∃ w : Fin n → V, LinearIndependent K w ∧ (E v = E w ∨ E v = -E w) ∧
      ∀ r : Fin n, r.val < m → ∀ t, t ≠ r → b.repr (w t) r = 0 := by
  induction m with
  | zero => exact ⟨v, hv, Or.inl rfl, fun r hr => absurd hr (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨w, hw, value, done⟩ := ih (by omega)
    let i : Fin n := ⟨m, hm⟩
    obtain ⟨t, hit, ht⟩ := pivot b w hw i fun r hr => done r hr
    -- The exchange brings a vector with a coordinate at `b i` to the place `i`.
    obtain ⟨u, hu, valueu, doneu, hui⟩ : ∃ u : Fin n → V, LinearIndependent K u ∧
        (E v = E u ∨ E v = -E u) ∧
        (∀ r : Fin n, r.val < m → ∀ s, s ≠ r → b.repr (u s) r = 0) ∧ b.repr (u i) i ≠ 0 := by
      by_cases hti : i = t
      · exact ⟨w, hw, value, done, by rw [hti] at ht ⊢; exact ht⟩
      · refine ⟨w ∘ swap i t, hw.comp _ (swap i t).injective, ?_, ?_, by simpa using ht⟩
        · rw [hE.exchange w i t hti, neg_neg]; exact value.symm
        · intro r hr s hs
          have hri : r ≠ i := by rintro rfl; exact lt_irrefl _ hr
          have hrt : r ≠ t := by
            rintro rfl
            have : m ≤ r.val := hit
            omega
          refine done r hr _ fun h => hs ?_
          have := congrArg (swap i t) h
          rwa [swap_apply_self, swap_apply_of_ne_of_ne hri hrt] at this
    -- The slides clear the coordinate at `b i` of all other vectors.
    let c : Fin n → K := fun s => if s = i then 0 else -(b.repr (u s) i / b.repr (u i) i)
    have hc : c i = 0 := by simp [c]
    refine ⟨fun s => u s + c s • u i, ?_, ?_, ?_⟩
    · exact (linearIndependent_add_smul_iff hc).mpr hu
    · rw [hE.clear u i c hc]; exact valueu
    · intro r hr s hs
      rw [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
      by_cases hri : r = i
      · subst hri
        simp only [c, ite_eq_right hs]
        field_simp
        ring
      · have hrm : r.val < m := by
          have : r.val ≠ m := fun h => hri (Fin.ext h)
          omega
        rw [doneu r hrm s hs, doneu r hrm i (Ne.symm hri), mul_zero, add_zero]

/-- Step 3. -/
lemma Good.independent (hE : Good E) (b : Basis (Fin n) K V) (v : Fin n → V)
    (hv : LinearIndependent K v) :
    ∃ d : Fin n → K, E v = (∏ r, d r) * E b ∨ E v = -((∏ r, d r) * E b) := by
  obtain ⟨w, -, value, done⟩ := hE.rounds b v hv n le_rfl
  refine ⟨fun r => b.repr (w r) r, ?_⟩
  have stretched : w = fun r => b.repr (w r) r • b r := by
    funext r
    apply b.repr.injective
    ext s
    by_cases hs : r = s
    · subst hs; simp
    · simp [done s s.isLt r hs, hs]
  rwa [← hE.factors b, ← stretched]

/-- The determinant of the coordinates is good, being multilinear and alternating. -/
lemma good_det (b : Basis (Fin n) K V) : Good (fun v => b.det v) where
  stretch v i c := by
    beta_reduce
    rw [AlternatingMap.map_update_smul, update_eq_self, smul_eq_mul]
  slide v i j c hij := by
    have equal : b.det (update v i (v j)) = 0 :=
      b.det.map_eq_zero_of_eq _ (by simp [hij.symm]) hij
    beta_reduce
    rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul, update_eq_self, equal,
      smul_zero, add_zero]

/-- lin.volume.shears.proof: a map with (a) and (b) is a volume, that is, multilinear and
alternating, and it is the determinant of the coordinates times its value at the basis. -/
theorem shears (b : Basis (Fin n) K V) (D : (Fin n → V) → K)
    (stretching : Stretching D) (sliding : Sliding D) :
    (∃ ω : V [⋀^Fin n]→ₗ[K] K, ∀ v, D v = ω v) ∧
    ∀ v : Fin n → V, D v = (Matrix.of fun i j => b.repr (v j) i).det * D b := by
  -- Step 4: the difference of the two functions.
  let E : (Fin n → V) → K := fun v => D v - D b * b.det v
  have hE : Good E := by
    constructor
    · intro v i c
      have := (good_det b).stretch v i c
      simp only [E] at this ⊢
      rw [stretching, this]; ring
    · intro v i j c hij
      have := (good_det b).slide v i j c hij
      simp only [E] at this ⊢
      rw [sliding v i j c hij, this]
  have atBasis : E b = 0 := by simp [E, b.det_self]
  have zero (v : Fin n → V) : E v = 0 := by
    by_cases hv : LinearIndependent K v
    · obtain ⟨d, h | h⟩ := hE.independent b v hv <;> simpa [atBasis] using h
    · exact hE.dependent v hv
  have formula (v : Fin n → V) : D v = D b * b.det v := sub_eq_zero.mp (zero v)
  refine ⟨⟨D b • b.det, fun v => by simpa using formula v⟩, fun v => ?_⟩
  rw [formula v, mul_comm]
  rfl

end Arche.Lessons.First.L2Volume.Shears
