import Arche.Lessons.LatticePolytopes.Shared
import Arche.Lessons.LatticePolytopes.HalfOpen
import Mathlib.Data.Set.Card.Arithmetic

open Module Set Polynomial
open scoped Pointwise Nat

noncomputable section
namespace Arche.Lessons.LatticePolytopes.Ehrhart
open Shared HalfOpen

/-! ### One cone filled with boxes -/

section Box
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} {w : Fin N → V}

/-- The lattice points of the box over `I` whose walls are given away according to `A`. -/
def box (w : Fin N → V) (Λ : Submodule ℤ V) (I A : Finset (Fin N)) : Set V :=
  {p | p ∈ Λ ∧ ∀ i ∈ I, (i ∈ A → 0 < crd w I p i ∧ crd w I p i ≤ 1) ∧
    (i ∉ A → 0 ≤ crd w I p i ∧ crd w I p i < 1)}

/-- Discreteness and heights: what is used about the lattice `Λ` and the height `h`. -/
structure Setting (w : Fin N → V) (Λ : Submodule ℤ V) (h : V →ₗ[ℝ] ℝ) : Prop where
  mem : ∀ i, w i ∈ Λ
  one : ∀ i, h (w i) = 1
  int : ∀ p ∈ Λ, ∃ m : ℤ, (m : ℝ) = h p
  fin : ∀ S : Set V, Bornology.IsBounded S → (S ∩ Λ).Finite

variable {Λ : Submodule ℤ V} {h : V →ₗ[ℝ] ℝ}

lemma height (st : Setting w Λ h) {I : Finset (Fin N)} (hI : IsBase w I) (x : V) :
    h x = ∑ i ∈ I, crd w I x i := by
  conv_lhs => rw [← crd_sum hI x]
  simp [st.one]

lemma box_unit {I A : Finset (Fin N)} {p : V} (hp : p ∈ box w Λ I A) {i : Fin N} (hi : i ∈ I) :
    0 ≤ crd w I p i ∧ crd w I p i ≤ 1 := by
  by_cases h : i ∈ A
  · exact ⟨((hp.2 i hi).1 h).1.le, ((hp.2 i hi).1 h).2⟩
  · exact ⟨((hp.2 i hi).2 h).1, ((hp.2 i hi).2 h).2.le⟩

lemma box_finite (st : Setting w Λ h) {I : Finset (Fin N)} (hI : IsBase w I)
    (A : Finset (Fin N)) : (box w Λ I A).Finite := by
  refine (st.fin (Metric.closedBall 0 (∑ i ∈ I, ‖w i‖)) Metric.isBounded_closedBall).subset ?_
  intro p hp
  refine ⟨?_, hp.1⟩
  rw [mem_closedBall_zero_iff, ← crd_sum hI p]
  refine norm_sum_le_of_le _ fun i hi => ?_
  have := box_unit hp hi
  rw [norm_smul, Real.norm_of_nonneg this.1]
  exact mul_le_of_le_one_left (norm_nonneg _) this.2

open Classical in
/-- The box as a finite set. -/
def boxF (w : Fin N → V) (Λ : Submodule ℤ V) (I A : Finset (Fin N)) : Finset V :=
  if h : (box w Λ I A).Finite then h.toFinset else ∅

lemma mem_boxF (st : Setting w Λ h) {I : Finset (Fin N)} (hI : IsBase w I) (A : Finset (Fin N))
    {p : V} : p ∈ boxF w Λ I A ↔ p ∈ box w Λ I A := by
  simp [boxF, box_finite st hI A]

/-- The height of a box point, as an integer. -/
lemma floor_height (st : Setting w Λ h) {p : V} (hp : p ∈ Λ) : ((⌊h p⌋ : ℤ) : ℝ) = h p := by
  obtain ⟨m, hm⟩ := st.int p hp
  rw [← hm, Int.floor_intCast]

lemma height_nonneg (st : Setting w Λ h) {I A : Finset (Fin N)} (hI : IsBase w I) {p : V}
    (hp : p ∈ box w Λ I A) : 0 ≤ ⌊h p⌋ := by
  rw [Int.floor_nonneg, height st hI]
  exact Finset.sum_nonneg fun i hi => (box_unit hp hi).1

lemma height_le (st : Setting w Λ h) {I A : Finset (Fin N)} (hI : IsBase w I) {p : V}
    (hp : p ∈ box w Λ I A) : ⌊h p⌋ ≤ I.card := by
  have : h p ≤ I.card := by
    rw [height st hI, Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_le_sum fun i hi => by simpa using (box_unit hp hi).2
  have := floor_height st hp.1 ▸ this
  exact_mod_cast this

lemma height_lt (st : Setting w Λ h) {I A : Finset (Fin N)} (hI : IsBase w I) {j : Fin N}
    (hj : j ∈ I) (hjA : j ∉ A) {p : V} (hp : p ∈ box w Λ I A) : ⌊h p⌋ < I.card := by
  have : h p < I.card := by
    rw [height st hI, Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_lt_sum (fun i hi => by simpa using (box_unit hp hi).2) ⟨j, hj, ?_⟩
    simpa using ((hp.2 j hj).2 hjA).2
  have := floor_height st hp.1 ▸ this
  exact_mod_cast this

/-- Two numbers of one half-open unit interval with an integral difference are equal. -/
lemma unit_unique {x y : ℝ} {m : ℤ} (hxy : x - y = m)
    (h : (0 < x ∧ x ≤ 1) ∧ (0 < y ∧ y ≤ 1) ∨ (0 ≤ x ∧ x < 1) ∧ (0 ≤ y ∧ y < 1)) : x = y := by
  have h1 : (m : ℝ) < 1 := by rcases h with h | h <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  have h2 : (-1 : ℝ) < m := by rcases h with h | h <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]
  have : m = 0 := by
    have : m < 1 := by exact_mod_cast h1
    have : -1 < m := by exact_mod_cast h2
    omega
  rw [this, Int.cast_zero] at hxy
  linarith

lemma crd_shift {I : Finset (Fin N)} (hI : IsBase w I) (p : V) (m : Fin N → ℕ) {i : Fin N}
    (hi : i ∈ I) : crd w I (p + ∑ i ∈ I, (m i : ℝ) • w i) i = crd w I p i + m i := by
  rw [map_add, Pi.add_apply, crd_eq hI (fun i => (m i : ℝ)) rfl hi]

/-- Step 2, the count in one half-open cone at the height `t`, by translates of the box. -/
lemma count_cell (st : Setting w Λ h) {d : ℕ} {I A : Finset (Fin N)} (hI : IsBase w I)
    (hA : A ⊆ I) (hd : I.card = d + 1) (t : ℕ)
    (ht : ∀ p ∈ box w Λ I A, ⌊h p⌋ ≤ t + d) :
    {z | z ∈ half w I A ∧ z ∈ Λ ∧ h z = t}.Finite ∧
    (({z | z ∈ half w I A ∧ z ∈ Λ ∧ h z = t}.ncard : ℕ) : ℚ) =
      ∑ p ∈ boxF w Λ I A, bin ((t : ℚ) - ⌊h p⌋ + d) d := by
  classical
  -- the tuples `m` that belong to a box point `p`
  let T (p : V) : Finset (Fin N → ℕ) :=
    if ⌊h p⌋ ≤ t then I.piAntidiag (t - ⌊h p⌋).toNat else ∅
  let f (q : (_ : V) × (Fin N → ℕ)) : V := q.1 + ∑ i ∈ I, (q.2 i : ℝ) • w i
  have hT (p : V) (m : Fin N → ℕ) : m ∈ T p ↔
      (⌊h p⌋ : ℤ) + ∑ i ∈ I, (m i : ℤ) = t ∧ ∀ i, m i ≠ 0 → i ∈ I := by
    simp only [T]
    split_ifs with hp
    · rw [Finset.mem_piAntidiag, ← Nat.cast_inj (R := ℤ), Int.toNat_of_nonneg (by omega)]
      push_cast
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
    · simp only [Finset.notMem_empty, false_iff, not_and]
      intro he
      have : 0 ≤ ∑ i ∈ I, (m i : ℤ) := Finset.sum_nonneg fun i _ => by positivity
      omega
  have himg : {z | z ∈ half w I A ∧ z ∈ Λ ∧ h z = t} = f '' ((boxF w Λ I A).sigma T : Set _) := by
    ext z
    simp only [mem_image, Finset.mem_coe, Finset.mem_sigma, mem_boxF st hI, hT, Sigma.exists,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hz, hzΛ, hzt⟩
      rw [mem_half hI hA] at hz
      -- subtract the integer part, or the largest smaller integer
      let m (i : Fin N) : ℕ :=
        if i ∈ I then (if i ∈ A then (⌈crd w I z i⌉ - 1).toNat else ⌊crd w I z i⌋.toNat) else 0
      have hmA : ∀ i ∈ I, i ∈ A → (m i : ℝ) = ⌈crd w I z i⌉ - 1 := by
        intro i hi hiA
        have : 0 < ⌈crd w I z i⌉ := Int.ceil_pos.mpr (hz.2 i hiA)
        simp only [m, hi, hiA, ite_true]
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]; push_cast; ring
      have hmB : ∀ i ∈ I, i ∉ A → (m i : ℝ) = ⌊crd w I z i⌋ := by
        intro i hi hiA
        have : 0 ≤ ⌊crd w I z i⌋ := Int.floor_nonneg.mpr (hz.1 i hi)
        simp only [m, hi, hiA, ite_true, ite_false]
        rw [← Int.cast_natCast, Int.toNat_of_nonneg this]
      let u := ∑ i ∈ I, (m i : ℝ) • w i
      have hu : u ∈ Λ := Submodule.sum_mem _ fun i _ => by
        have := Λ.smul_mem (m i : ℤ) (st.mem i)
        rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at this
      have hc : ∀ i ∈ I, crd w I (z - u) i = crd w I z i - m i := fun i hi => by
        rw [map_sub, Pi.sub_apply, crd_eq hI (fun i => (m i : ℝ)) rfl hi]
      have hhu : h u = ∑ i ∈ I, (m i : ℝ) := by simp [u, st.one]
      have hpΛ : z - u ∈ Λ := Λ.sub_mem hzΛ hu
      refine ⟨z - u, m, ⟨⟨hpΛ, fun i hi => ⟨fun hiA => ?_, fun hiA => ?_⟩⟩, ?_, ?_⟩, ?_⟩
      · rw [hc i hi, hmA i hi hiA]
        exact ⟨by linarith [Int.ceil_lt_add_one (crd w I z i)],
          by linarith [Int.le_ceil (crd w I z i)]⟩
      · rw [hc i hi, hmB i hi hiA]
        exact ⟨by linarith [Int.floor_le (crd w I z i)],
          by linarith [Int.lt_floor_add_one (crd w I z i)]⟩
      · have : ((⌊h (z - u)⌋ : ℤ) : ℝ) + ∑ i ∈ I, (m i : ℝ) = t := by
          rw [floor_height st hpΛ, map_sub, hhu, hzt]; ring
        exact_mod_cast this
      · intro i hi
        by_contra hn
        exact hi (by simp [m, hn])
      · simp [f, u]
    · rintro ⟨p, m, ⟨hp, hm, -⟩, rfl⟩
      simp only [f]
      refine ⟨(mem_half hI hA _).mpr ⟨fun i hi => ?_, fun i hi => ?_⟩, ?_, ?_⟩
      · rw [crd_shift hI p m hi]
        exact add_nonneg (box_unit hp hi).1 (Nat.cast_nonneg _)
      · rw [crd_shift hI p m (hA hi)]
        exact add_pos_of_pos_of_nonneg ((hp.2 i (hA hi)).1 hi).1 (Nat.cast_nonneg _)
      · refine Λ.add_mem hp.1 (Submodule.sum_mem _ fun i _ => ?_)
        have := Λ.smul_mem (m i : ℤ) (st.mem i)
        rwa [← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast] at this
      · have : ((⌊h p⌋ : ℤ) : ℝ) + ∑ i ∈ I, (m i : ℝ) = t := by exact_mod_cast hm
        rw [map_add, ← floor_height st hp.1, ← this]
        simp [st.one]
  -- each point comes from one pair only
  have hinj : InjOn f ((boxF w Λ I A).sigma T : Set _) := by
    rintro ⟨p, m⟩ h1 ⟨p', m'⟩ h2 he
    simp only [Finset.mem_coe, Finset.mem_sigma, mem_boxF st hI, hT] at h1 h2
    simp only [f] at he
    have hcr : ∀ i ∈ I, crd w I p i + m i = crd w I p' i + m' i := fun i hi => by
      rw [← crd_shift hI p m hi, he, crd_shift hI p' m' hi]
    have hpp : ∀ i ∈ I, crd w I p i = crd w I p' i := by
      intro i hi
      refine unit_unique (m := (m' i : ℤ) - m i) (by push_cast; linarith [hcr i hi]) ?_
      by_cases hiA : i ∈ A
      · exact .inl ⟨(h1.1.2 i hi).1 hiA, (h2.1.2 i hi).1 hiA⟩
      · exact .inr ⟨(h1.1.2 i hi).2 hiA, (h2.1.2 i hi).2 hiA⟩
    have e1 : p = p' := by
      rw [← crd_sum hI p, ← crd_sum hI p']
      exact Finset.sum_congr rfl fun i hi => by rw [hpp i hi]
    have e2 : m = m' := by
      funext i
      by_cases hi : i ∈ I
      · have := hcr i hi
        rw [hpp i hi] at this
        exact_mod_cast add_left_cancel this
      · have a : m i = 0 := by by_contra h; exact hi (h1.2.2 i h)
        have b : m' i = 0 := by by_contra h; exact hi (h2.2.2 i h)
        rw [a, b]
    rw [e1, e2]
  refine ⟨himg ▸ (Finset.finite_toSet _).image f, ?_⟩
  rw [himg, hinj.ncard_image, ncard_coe_finset, Finset.card_sigma, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hb := ht p ((mem_boxF st hI A).mp hp)
  simp only [T]
  split_ifs with hpt
  · rw [card_tuples I hd, ← bin_nat]
    congr 1
    push_cast
    have : (((t - ⌊h p⌋).toNat : ℤ) : ℚ) = ((t - ⌊h p⌋ : ℤ) : ℚ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [Int.cast_natCast] at this
    rw [this]; push_cast; ring
  · -- no tuples, and the binomial coefficient is `0`
    have e : (t : ℚ) - ⌊h p⌋ + d = ((t - ⌊h p⌋ + d : ℤ).toNat : ℕ) := by
      have : (((t - ⌊h p⌋ + d : ℤ).toNat : ℤ) : ℚ) = ((t - ⌊h p⌋ + d : ℤ) : ℚ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      rw [Int.cast_natCast] at this
      rw [this]; push_cast; ring
    rw [e, bin_nat, Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Step 3, the sum over disjoint cones. -/
lemma count_cells (st : Setting w Λ h) {d : ℕ} (X : Set V) (B : Finset (Finset (Fin N)))
    (A : Finset (Fin N) → Finset (Fin N)) (hX : X = ⋃ I ∈ B, half w I (A I))
    (hdj : (B : Set (Finset (Fin N))).PairwiseDisjoint fun I => half w I (A I))
    (hB : ∀ I ∈ B, IsBase w I) (hA : ∀ I ∈ B, A I ⊆ I) (hd : ∀ I ∈ B, I.card = d + 1) (t : ℕ)
    (ht : ∀ I ∈ B, ∀ p ∈ box w Λ I (A I), ⌊h p⌋ ≤ t + d) :
    (({z | z ∈ X ∧ z ∈ Λ ∧ h z = t}.ncard : ℕ) : ℚ) =
      ∑ I ∈ B, ∑ p ∈ boxF w Λ I (A I), bin ((t : ℚ) - ⌊h p⌋ + d) d := by
  classical
  have hc := fun I hI => count_cell st (hB I hI) (hA I hI) (hd I hI) t (ht I hI)
  have e : {z | z ∈ X ∧ z ∈ Λ ∧ h z = t} =
      ⋃ I ∈ B, {z | z ∈ half w I (A I) ∧ z ∈ Λ ∧ h z = t} := by
    ext z
    simp only [hX, mem_iUnion, exists_prop, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨I, hI, hz⟩, h2⟩; exact ⟨I, hI, hz, h2⟩
    · rintro ⟨I, hI, hz, h2⟩; exact ⟨⟨I, hI, hz⟩, h2⟩
  have hu := B.finite_toSet.ncard_biUnion (fun I hI => (hc I hI).1)
    fun I hI J hJ hne => (hdj hI hJ hne).mono (fun _ hz => hz.1) (fun _ hz => hz.1)
  simp only [Finset.mem_coe] at hu
  rw [← Finset.sum_congr rfl fun I hI => (hc I hI).2, ← Nat.cast_sum, e, Nat.cast_inj, hu,
    ← finsum_mem_coe_finset]
  simp

end Box

/-! ### The cone over a polytope -/

section Lift
variable {n N : ℕ}

/-- The space generated by the vectors `(v i, 1)`; the last coordinate is a separate factor. -/
def Vs (v : Fin N → Fin n → ℝ) : Submodule ℝ ((Fin n → ℝ) × ℝ) :=
  Submodule.span ℝ (range fun i => (v i, (1 : ℝ)))

/-- The vectors `w i = (v i, 1)`. -/
def lift (v : Fin N → Fin n → ℝ) (i : Fin N) : Vs v :=
  ⟨(v i, 1), Submodule.subset_span ⟨i, rfl⟩⟩

/-- The last coordinate. -/
def ht (v : Fin N → Fin n → ℝ) : Vs v →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (Vs v).subtype

/-- The points with integer coordinates in the space. -/
def Λ (v : Fin N → Fin n → ℝ) : Submodule ℤ (Vs v) where
  carrier := {z | z.1.1 ∈ lat n ∧ ∃ m : ℤ, (m : ℝ) = z.1.2}
  add_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := hx.2
    obtain ⟨b, hb⟩ := hy.2
    exact ⟨(lat n).add_mem hx.1 hy.1, a + b, by simp [ha, hb]⟩
  zero_mem' := ⟨(lat n).zero_mem, 0, by simp⟩
  smul_mem' c x hx := by
    obtain ⟨a, ha⟩ := hx.2
    exact ⟨(lat n).smul_mem c hx.1, c * a, by simp [ha]⟩

variable {v : Fin N → Fin n → ℝ}

lemma gen (v : Fin N → Fin n → ℝ) : Submodule.span ℝ (range (lift v)) = ⊤ := by
  have : range (lift v) = ((↑) : Vs v → _) ⁻¹' (range fun i => (v i, (1 : ℝ))) := by
    ext z
    simp only [mem_range, mem_preimage, lift, Subtype.ext_iff]
  rw [this]
  exact Submodule.span_span_coe_preimage

lemma sum_lift (a : Fin N → ℝ) :
    ((∑ i, a i • lift v i : Vs v) : (Fin n → ℝ) × ℝ) = (∑ i, a i • v i, ∑ i, a i) := by
  ext <;> simp [lift, Prod.fst_sum, Prod.snd_sum]

lemma mem_Vs (z : (Fin n → ℝ) × ℝ) :
    z ∈ Vs v ↔ ∃ a : Fin N → ℝ, ∑ i, a i • v i = z.1 ∧ ∑ i, a i = z.2 := by
  rw [Vs, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun a => ?_
  rw [Prod.ext_iff]
  simp [Prod.fst_sum, Prod.snd_sum]

lemma setting (hv : ∀ i, v i ∈ lat n) : Setting (lift v) (Λ v) (ht v) where
  mem i := ⟨hv i, 1, by simp [lift]⟩
  one i := by simp [ht, lift]
  int p hp := hp.2
  fin S hS := by
    -- both coordinates have finitely many possible values
    have b1 : Bornology.IsBounded ((fun z : Vs v => z.1.1) '' S) :=
      ((ContinuousLinearMap.fst ℝ _ _).comp (Vs v).subtypeL).lipschitzWith.isBounded_image hS
    have b2 : Bornology.IsBounded ((fun z : Vs v => fun _ : Fin 1 => z.1.2) '' S) :=
      ((ContinuousLinearMap.pi fun _ : Fin 1 =>
        ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp (Vs v).subtypeL).lipschitzWith.isBounded_image hS
    refine Set.Finite.of_finite_image (f := fun z : Vs v => (z.1.1, fun _ : Fin 1 => z.1.2))
      (((finite_lat b1).prod (finite_lat b2)).subset ?_) ?_
    · rintro _ ⟨z, ⟨hz, hl⟩, rfl⟩
      exact ⟨⟨⟨z, hz, rfl⟩, hl.1⟩, ⟨z, hz, rfl⟩, fun _ => hl.2⟩
    · intro z _ z' _ he
      have h1 := (Prod.ext_iff.mp he).1
      have h2 := congrFun (Prod.ext_iff.mp he).2 0
      exact Subtype.ext (Prod.ext h1 h2)

/-- Step 1: the points of the cone at the height `t` are the points of `tP`. -/
lemma mem_cone_iff (hN : 0 < N) {t : ℝ} (h0 : 0 ≤ t) (z : Vs v) (hz : ht v z = t) :
    z ∈ cone (lift v) ↔ z.1.1 ∈ t • convexHull ℝ (range v) := by
  have hz : z.1.2 = t := hz
  have e : z ∈ cone (lift v) ↔ ∃ a : Fin N → ℝ, (∀ i, 0 ≤ a i) ∧ ∑ i, a i • v i = z.1.1 ∧
      ∑ i, a i = t := by
    refine exists_congr fun a => and_congr_right fun _ => ?_
    rw [Subtype.ext_iff, sum_lift, Prod.ext_iff, hz]
  rw [e, mem_smul_set]
  constructor
  · rintro ⟨a, ha, h1, h2⟩
    rcases h0.eq_or_lt with h | h
    · -- at the height `0` there is only `0`
      have : ∀ i, a i = 0 := by
        have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => ha i).mp (h2.trans h.symm)
        exact fun i => this i (Finset.mem_univ i)
      refine ⟨v ⟨0, hN⟩, subset_convexHull ℝ _ (mem_range_self _), ?_⟩
      rw [← h1, ← h]; simp [this]
    · refine ⟨t⁻¹ • z.1.1, (mem_hull_range v _).mpr ⟨fun i => t⁻¹ * a i,
        fun i => mul_nonneg (inv_nonneg.mpr h0) (ha i), ?_, ?_⟩, smul_inv_smul₀ h.ne' _⟩
      · rw [← Finset.mul_sum, h2, inv_mul_cancel₀ h.ne']
      · simp only [mul_smul, ← Finset.smul_sum, h1]
  · rintro ⟨x, hx, he⟩
    obtain ⟨a, ha, h1, rfl⟩ := (mem_hull_range v x).mp hx
    refine ⟨fun i => t * a i, fun i => mul_nonneg h0 (ha i), ?_, ?_⟩
    · rw [← he, Finset.smul_sum]; simp only [mul_smul]
    · rw [← Finset.mul_sum, h1, mul_one]

/-- The points `(u, 0)` of the space are those with `u` in the direction of the affine span. -/
lemma mem_direction (hN : 0 < N) (u : Fin n → ℝ) :
    (u, (0 : ℝ)) ∈ Vs v ↔ u ∈ (affineSpan ℝ (convexHull ℝ (range v))).direction := by
  rw [affineSpan_convexHull, direction_affineSpan]
  constructor
  · intro h
    obtain ⟨a, h1, h2⟩ := (mem_Vs _).mp h
    have : u = ∑ i, a i • (v i - v ⟨0, hN⟩) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      rw [h1, h2]; simp
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (mem_range_self i) (mem_range_self _))
  · intro h
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ v ⟨0, hN⟩] at h
    have le : Submodule.span ℝ (range fun i => v i -ᵥ v ⟨0, hN⟩) ≤
        (Vs v).comap (LinearMap.inl ℝ (Fin n → ℝ) ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      have := (Vs v).sub_mem (lift v i).2 (lift v ⟨0, hN⟩).2
      simpa [lift] using this
    exact le h

/-- Step 1: the affine span consists of the `x` with `(x, 1)` in the space. The form with `t` is
used for `tP`. -/
lemma mem_aff (hN : 0 < N) {t : ℝ} (h0 : 0 < t) (x : Fin n → ℝ) :
    x ∈ affineSpan ℝ (t • convexHull ℝ (range v)) ↔ (x, t) ∈ Vs v := by
  have e : t • convexHull ℝ (range v) = convexHull ℝ (range fun i => t • v i) := by
    rw [← convexHull_smul, ← range_smul]
  have m0 : t • v ⟨0, hN⟩ ∈ affineSpan ℝ (t • convexHull ℝ (range v)) :=
    subset_affineSpan ℝ _ (smul_mem_smul_set (subset_convexHull ℝ _ (mem_range_self _)))
  have w0 : (t • v ⟨0, hN⟩, t) ∈ Vs v := by
    have := (Vs v).smul_mem t (lift v ⟨0, hN⟩).2
    simpa [lift] using this
  have dir : (affineSpan ℝ (t • convexHull ℝ (range v))).direction =
      (affineSpan ℝ (convexHull ℝ (range v))).direction := by
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_smul h0.ne']
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem m0, dir, vsub_eq_sub, ← mem_direction hN]
  constructor <;> intro h
  · have := (Vs v).add_mem h w0
    simpa using this
  · have := (Vs v).sub_mem h w0
    simpa using this

/-- Step 1: the space has the dimension `d + 1`. -/
lemma finrank_Vs (hN : 0 < N) : finrank ℝ (Vs v) = pdim (convexHull ℝ (range v)) + 1 := by
  have rn := (ht v).finrank_range_add_finrank_ker
  have r1 : LinearMap.range (ht v) = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun s => ⟨s • lift v ⟨0, hN⟩, ?_⟩
    simp [ht, lift]
  have k : finrank ℝ (LinearMap.ker (ht v)) = pdim (convexHull ℝ (range v)) := by
    refine LinearEquiv.finrank_eq
      { toFun := fun z => ⟨z.1.1.1, (mem_direction hN _).mp (by
          have : z.1.1.2 = 0 := z.2
          rw [← this]; exact z.1.2)⟩
        invFun := fun u => ⟨⟨(u.1, 0), (mem_direction hN _).mpr u.2⟩, by simp [ht]⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun z => by
          have : z.1.1.2 = 0 := z.2
          exact Subtype.ext (Subtype.ext (Prod.ext rfl this.symm))
        right_inv := fun _ => rfl }
  rw [r1, finrank_top, finrank_self, k] at rn
  omega

lemma card_base (hN : 0 < N) {I : Finset (Fin N)} (hI : IsBase (lift v) I) :
    I.card = pdim (convexHull ℝ (range v)) + 1 := by
  rw [← finrank_Vs hN, finrank_eq_card_basis (Basis.mk hI.1 hI.2.ge), Fintype.card_coe]

/-- Lattice points of a set `X` of `tP` correspond to lattice points at the height `t`. -/
lemma pts_eq {t : ℕ} (X : Set (Fin n → ℝ)) (Y : Set (Vs v))
    (h1 : ∀ x ∈ X, (x, (t : ℝ)) ∈ Vs v)
    (h2 : ∀ z : Vs v, ht v z = t → (z ∈ Y ↔ z.1.1 ∈ X)) :
    pts X = {z | z ∈ Y ∧ z ∈ Λ v ∧ ht v z = t}.ncard := by
  have inj : InjOn (fun z : Vs v => z.1.1) {z | z ∈ Y ∧ z ∈ Λ v ∧ ht v z = t} := by
    intro z hz z' hz' he
    exact Subtype.ext (Prod.ext he (hz.2.2.trans hz'.2.2.symm))
  rw [pts, ← inj.ncard_image]
  congr 1
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    exact ⟨⟨(x, t), h1 x hx⟩, ⟨(h2 _ rfl).mpr hx, ⟨hl, t, by simp⟩, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hl, hzt⟩, rfl⟩
    exact ⟨(h2 z hzt).mp hz, hl.1⟩

/-- Step 1: `L_P(t)` counts the lattice points of the cone at the height `t`. -/
lemma L_eq (hN : 0 < N) (t : ℕ) : L (convexHull ℝ (range v)) t =
    {z | z ∈ cone (lift v) ∧ z ∈ Λ v ∧ ht v z = t}.ncard := by
  refine pts_eq _ _ (fun x hx => ?_) fun z hz => mem_cone_iff hN t.cast_nonneg z hz
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨a, -, h1, rfl⟩ := (mem_hull_range v y).mp hy
  refine (mem_Vs _).mpr ⟨fun i => t * a i, ?_, ?_⟩
  · simp only [mul_smul, ← Finset.smul_sum]
  · rw [← Finset.mul_sum, h1, mul_one]

/-- Steps 2 and 3 for the cone over a polytope, with a generic point `y`. -/
lemma L_sum (hN : 0 < N) (hv : ∀ i, v i ∈ lat n) {y : Vs v} {B : Finset (Finset (Fin N))}
    (hB : ∀ I ∈ B, IsBase (lift v) I)
    (hC : cone (lift v) = ⋃ I ∈ B, half (lift v) I (neg (lift v) I y))
    (hdj : (B : Set (Finset (Fin N))).PairwiseDisjoint
      fun I => half (lift v) I (neg (lift v) I y))
    (hp : ∀ I ∈ B, (pos (lift v) I y).Nonempty) (t : ℕ) :
    (L (convexHull ℝ (range v)) t : ℚ) =
      ∑ I ∈ B, ∑ p ∈ boxF (lift v) (Λ v) I (neg (lift v) I y),
        bin ((t : ℚ) - ⌊ht v p⌋ + pdim (convexHull ℝ (range v))) (pdim (convexHull ℝ (range v))) := by
  rw [L_eq hN]
  refine count_cells (setting hv) _ B _ hC hdj hB (fun I _ => neg_subset I y)
    (fun I hI => card_base hN (hB I hI)) t fun I hI p hpb => ?_
  have := height_le (setting hv) (hB I hI) hpb
  obtain ⟨j, hj⟩ := hp I hI
  have := height_lt (setting hv) (hB I hI) (pos_subset I y hj) (fun h => by
    exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2) hpb
  have := card_base hN (hB I hI)
  omega

end Lift

/-- geo.lattice-polytopes.ehrhart.proof. -/
theorem ehrhart {n : ℕ} {P : Set (Fin n → ℝ)} (hP : IsLatticePolytope P) :
    ∃ h : ℕ → ℕ, h 0 = 1 ∧
      (∀ t : ℕ, (L P t : ℚ) =
        ∑ j ∈ Finset.range (pdim P + 1), h j * bin ((t : ℚ) - j + pdim P) (pdim P)) ∧
      (∀ x : ℚ, (ehr P).eval x =
        ∑ j ∈ Finset.range (pdim P + 1), h j * bin (x - j + pdim P) (pdim P)) ∧
      (∀ t : ℕ, (L P t : ℚ) = (ehr P).eval (t : ℚ)) ∧
      (∀ q : ℚ[X], (∀ t : ℕ, (L P t : ℚ) = q.eval (t : ℚ)) → q = ehr P) ∧
      (ehr P).natDegree = pdim P ∧ (ehr P).eval 0 = 1 := by
  classical
  obtain ⟨N, v, hN, hv, rfl⟩ := hP.exists_fin
  set P := convexHull ℝ (range v)
  set d := pdim P
  have st := setting hv
  obtain ⟨⟨⟨y, hy, hg⟩, -⟩, B, hB, hall⟩ := halfOpen (w := lift v) (ht v) st.one (gen v)
    (by rw [finrank_Vs hN]; omega)
  obtain ⟨hC, hdj, -, -, hpos⟩ := hall y hy hg
  have hL := L_sum hN hv hB hC hdj hpos
  -- the numbers `h j`
  let G := B.sigma fun I => boxF (lift v) (Λ v) I (neg (lift v) I y)
  let g (q : (_ : Finset (Fin N)) × Vs v) : ℕ := ⌊ht v q.2⌋.toNat
  let h (j : ℕ) : ℕ := {q ∈ G | g q = j}.card
  have hG : ∀ q ∈ G, ((g q : ℕ) : ℚ) = ⌊ht v q.2⌋ ∧ g q ∈ Finset.range (d + 1) := by
    rintro ⟨I, p⟩ hq
    obtain ⟨hI, hpb⟩ := Finset.mem_sigma.mp hq
    have hpb := (mem_boxF st (hB I hI) _).mp hpb
    obtain ⟨j, hj⟩ := hpos I hI
    have a := height_nonneg st (hB I hI) hpb
    have b := height_lt st (hB I hI) (pos_subset I y hj) (fun h =>
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp h).2) hpb
    have c : I.card = d + 1 := card_base hN (hB I hI)
    rw [c] at b
    constructor
    · simp only [g]
      rw [← Int.cast_natCast, Int.toNat_of_nonneg a]
    · simp only [g, Finset.mem_range]; push_cast at b; omega
  have hsum : ∀ t : ℕ, (L P t : ℚ) =
      ∑ j ∈ Finset.range (d + 1), h j * bin ((t : ℚ) - j + d) d := by
    intro t
    rw [hL t, Finset.sum_sigma', ← Finset.sum_fiberwise_of_maps_to fun q hq => (hG q hq).2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq, hj⟩ := Finset.mem_filter.mp hq
    rw [← (hG q hq).1, hj]
  -- Step 4
  let q : ℚ[X] := ∑ j ∈ Finset.range (d + 1), C (h j : ℚ) * binPoly d (d - j)
  have hq : ∀ x : ℚ, q.eval x = ∑ j ∈ Finset.range (d + 1), h j * bin (x - j + d) d := by
    intro x
    simp only [q, eval_finsetSum, eval_mul, eval_C, eval_binPoly]
    exact Finset.sum_congr rfl fun j _ => by rw [show x + (d - j) = x - j + d by ring]
  have hqL : ∀ t : ℕ, (L P t : ℚ) = q.eval (t : ℚ) := fun t => by rw [hsum, hq]
  have he : ehr P = q := ehr_eq hqL
  have hz : L P 0 = 1 := by
    have : (((0 : ℕ) : ℝ) • P) = {0} := by
      rw [Nat.cast_zero, zero_smul_set hP.nonempty]; rfl
    rw [L, pts, this, inter_eq_left.mpr (by simp), ncard_singleton]
  have h0 : h 0 = 1 := by
    have := hsum 0
    rw [hz, Finset.sum_eq_single 0] at this
    · rw [show ((0:ℕ):ℚ) - ((0:ℕ):ℚ) + d = (d : ℕ) by simp, bin_nat, Nat.choose_self] at this
      exact_mod_cast (by simpa using this.symm : (h 0 : ℚ) = 1)
    · intro j hj hj0
      have hj := Finset.mem_range.mp hj
      rw [show ((0:ℕ):ℚ) - j + d = ((d - j : ℕ) : ℚ) by rw [Nat.cast_sub (by omega)]; push_cast; ring,
        bin_nat, Nat.choose_eq_zero_of_lt (by omega)]
      simp
    · intro h; simp at h
  refine ⟨h, h0, hsum, fun x => he ▸ hq x, fun t => he ▸ hqL t, fun r hr => ?_, ?_, ?_⟩
  · exact (ehr_eq hr).symm
  · rw [he]
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
      exact (natDegree_C_mul_le _ _).trans (natDegree_binPoly_le _ _)
    · have : q.coeff d = (∑ j ∈ Finset.range (d + 1), (h j : ℚ)) * (d ! : ℚ)⁻¹ := by
        simp only [q, finsetSum_coeff, coeff_C_mul, coeff_binPoly, Finset.sum_mul]
      rw [this]
      have : 0 < ∑ j ∈ Finset.range (d + 1), (h j : ℚ) := by
        refine lt_of_lt_of_le one_pos ?_
        have := Finset.single_le_sum (f := fun j => (h j : ℚ)) (fun j _ => by positivity)
          (Finset.mem_range.mpr (Nat.succ_pos d))
        simpa [h0] using this
      positivity
  · have := hqL 0
    rw [hz] at this
    rw [he]; simpa using this.symm

end Arche.Lessons.LatticePolytopes.Ehrhart
