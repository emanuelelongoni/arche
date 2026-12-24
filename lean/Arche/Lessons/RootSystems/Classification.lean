import Arche.Lessons.RootSystems.ClassificationSeries

/-!
Step 8 of `grp.root-systems.classification.proof` and the whole theorem. The other steps are in
`ClassificationGraph` (1 to 5), `ClassificationDiagram`, `ClassificationModels` (6) and
`ClassificationSeries` (7).
-/

noncomputable section
open Arche.Lessons.RootSystems.Shared Arche.Lessons.RootSystems.Simple
open Arche.Lessons.RootSystems.CartanMatrix
namespace Arche.Lessons.RootSystems.Classification
open Dynkin ClassificationGraph ClassificationDiagram ClassificationModels ClassificationSeries

/-! ### Step 8: the single systems -/

/-- Products with a vector whose coordinates all have the same parity. -/
lemma halves {N : ℕ} {a : Fin N → ℤ} {p : ℤ} (h : ∀ i, a i % 2 = p) :
    ∃ a' : Fin N → ℤ, a = fun i => p + 2 * a' i :=
  ⟨fun i => a i / 2, funext fun i => by have := h i; simp only; omega⟩

lemma dot_halves {N : ℕ} (p q : ℤ) (a b : Fin N → ℤ) :
    dot (fun i => p + 2 * a i) (fun i => q + 2 * b i) =
      N * (p * q) + 2 * p * ∑ i, b i + 2 * q * ∑ i, a i + 4 * dot a b := by
  unfold dot
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have : ∀ f g : Fin N → ℤ, (∀ i, f i = g i) → ∑ i, f i = ∑ i, g i := fun f g h =>
    Finset.sum_congr rfl fun i _ => h i
  rw [this (fun i => p * (2 * b i)) (fun i => 2 * p * b i) (fun i => by ring),
    this (fun i => 2 * a i * q) (fun i => 2 * q * a i) (fun i => by ring),
    this (fun i => 2 * a i * (2 * b i)) (fun i => 4 * (a i * b i)) (fun i => by ring)]
  ring

/-- The parity is `0` or `1`. -/
def Par {N : ℕ} (a : Fin N → ℤ) : Prop := (∀ i, a i % 2 = 0) ∨ ∀ i, a i % 2 = 1

lemma Par.sub {N : ℕ} {a b : Fin N → ℤ} (ha : Par a) (hb : Par b) (k : ℤ) : Par (b - k • a) := by
  have key : ∀ i, (b - k • a) i % 2 = (b i % 2 - (k % 2) * (a i % 2)) % 2 := fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [Int.sub_emod, Int.mul_emod, Int.sub_emod (b i % 2)]
    rw [Int.emod_emod, Int.emod_emod, Int.sub_emod (b i % 2) (k % 2 * (a i % 2)), Int.emod_emod]
  have hk : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hk with hk | hk <;>
    first
    | (left; intro i; rw [key, ha, hb, hk]; norm_num; done)
    | (right; intro i; rw [key, ha, hb, hk]; norm_num; done)

lemma par_form {N : ℕ} {a : Fin N → ℤ} (h : Par a) :
    ∃ (p : ℤ) (a' : Fin N → ℤ), (p = 0 ∨ p = 1) ∧ a = fun i => p + 2 * a' i := by
  rcases h with h | h
  · obtain ⟨a', ha⟩ := halves h; exact ⟨0, a', .inl rfl, ha⟩
  · obtain ⟨a', ha⟩ := halves h; exact ⟨1, a', .inr rfl, ha⟩

/-- Twice the group `L` for `E_8`. -/
def L8 : Set (Fin 8 → ℤ) := {a | Par a ∧ 4 ∣ ∑ i, a i}

/-- The product of two elements of `L` is an integer; here both are doubled. -/
lemma L8_dot {a b : Fin 8 → ℤ} (ha : a ∈ L8) (hb : b ∈ L8) : 4 ∣ dot a b := by
  obtain ⟨p, a', hp, rfl⟩ := par_form ha.1
  obtain ⟨q, b', hq, rfl⟩ := par_form hb.1
  have h1 := ha.2
  have h2 := hb.2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1 h2
  rw [dot_halves]
  push_cast at *
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> omega

/-- The simple roots of `E_8`, doubled: `α_4` at the common end, then `α_2`; `α_3, α_1`;
`α_5, …, α_8`. -/
def rootE (l : Fin 3 → ℕ) : S l → Fin 8 → ℤ
  | none => ![0,-2,2,0,0,0,0,0]
  | some p => if p.1 = 0 then ![2,2,0,0,0,0,0,0] else
      if p.1 = 1 then (if p.2.val = 0 then ![-2,2,0,0,0,0,0,0] else ![1,-1,-1,-1,-1,-1,-1,1])
      else ![![0,0,-2,2,0,0,0,0], ![0,0,0,-2,2,0,0,0], ![0,0,0,0,-2,2,0,0],
        ![0,0,0,0,0,-2,2,0]] (Fin.ofNat 4 p.2.val)

/-- The vector `v` for `E_8`. -/
def vE : Fin 8 → ℤ := ![0,1,2,3,4,5,6,23]

/-- The product of `v` with a root of `E_8` is an integer different from `0`; the root is doubled. -/
lemma vE_ne {a : Fin 8 → ℤ} (ha : a ∈ L8) (h8 : dot a a = 8) : dot vE a ≠ 0 ∧ 2 ∣ dot vE a := by
  obtain ⟨p, a', hp, rfl⟩ := par_form ha.1
  have e : dot vE (fun i => p + 2 * a' i) = 44 * p + 2 * dot vE a' := by
    simp only [dot, vE, Fin.sum_univ_eight]; simp; ring
  rw [e]
  refine ⟨?_, by omega⟩
  rcases hp with rfl | rfl
  · -- integral coordinates
    have h2 : dot a' a' = 2 := by
      have := dot_halves 0 0 a' a'
      rw [h8] at this; omega
    have := dot_ne (w := vE) (by decide) (by decide) h2
    omega
  · -- all coordinates are `±1`
    have h1 : ∀ i, (1 + 2 * a' i) * (1 + 2 * a' i) = 1 := by
      have h3 : ∀ i, 0 ≤ (1 + 2 * a' i) * (1 + 2 * a' i) - 1 := fun i => by
        have : 0 ≤ a' i * (a' i + 1) := by
          rcases le_or_gt 0 (a' i) with h | h
          · positivity
          · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
        nlinarith
      have h4 : ∑ i, ((1 + 2 * a' i) * (1 + 2 * a' i) - 1) = 0 := by
        rw [Finset.sum_sub_distrib]
        change dot _ _ - _ = 0
        rw [h8]; simp
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h3 i).mp h4 i (Finset.mem_univ _)
      omega
    have h2 : ∀ i, a' i = 0 ∨ a' i = -1 := fun i => by
      rcases mul_self_eq_one_iff.mp (h1 i) with h | h <;> omega
    have h0 := h2 0
    have h1 := h2 1
    have h3 := h2 3
    have h4 := h2 4
    have h5 := h2 5
    have h6 := h2 6
    have h7 := h2 7
    have h2 := h2 2
    have e2 : dot vE a' = a' 1 + 2 * a' 2 + 3 * a' 3 + 4 * a' 4 + 5 * a' 5 + 6 * a' 6 + 23 * a' 7 := by
      simp [dot, vE, Fin.sum_univ_eight]
    rw [e2]
    omega

/-- The diagrams `E_8`, `E_7` and `E_6`. The roots of `E_8` are the elements of `L` with the
squared length `2`; for `E_7` and `E_6` take those in the space generated by the first `7` or `6`
simple roots. -/
theorem occurs_E (l : Fin 3 → ℕ)
    (h1 : ∀ i, Par (rootE l i) ∧ 4 ∣ ∑ x, rootE l i x)
    (h2 : ∀ i, dot (rootE l i) (rootE l i) = 8) (h3 : ∀ i, dot vE (rootE l i) = 2)
    (h4 : ∀ i j, i ≠ j → dot (rootE l i) (rootE l j) = -4 * arms l i j) :
    Occurs (⟨arms l, fun _ _ => False⟩ : Diagram (S l)) := by
  have a1 : ∀ i j, arms l i j ≤ 1 := by
    rintro (_ | i) (_ | j) <;> simp only [arms] <;> (try split_ifs) <;> omega
  refine occurs_int (V := S l) (N := 8) (c := 1/2) (by norm_num)
    {a | a ∈ L8 ∧ dot a a = 8} (K := 8) (fun a ha => ha.2.le) (fun a ha => ?_)
    (fun a ha b hb => ?_) (fun a ha b hb => ?_)
    (rootE l) (fun i => ⟨h1 i, h2 i⟩) vE (d := 2) (by norm_num) h3
    (fun a ha => vE_ne ha.1 ha.2) (fun i j hij => ?_) (fun i => ?_)
    (fun i j hij => ?_) (fun i j => ?_) (Ext.star_conn _)
  · rw [ha.2]; norm_num
  · obtain ⟨k, hk⟩ := L8_dot hb.1 ha.1
    have hk' : 2 * dot b a = k * dot a a := by rw [ha.2, hk]; ring
    refine ⟨k, hk', ⟨Par.sub ha.1.1 hb.1.1 k, ?_⟩, (dot_refl hk').trans hb.2⟩
    have e : ∑ i, (b - k • a) i = ∑ i, b i - k * ∑ i, a i := by
      simp [Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e]
    exact dvd_sub hb.1.2 (ha.1.2.mul_left k)
  · rw [ha.2, hb.2]; norm_num
  · rw [h4 i j hij]; omega
  · rcases i with _ | i <;> simp [arms]
  · rw [h2, h2, h4 i j hij]
    have := a1 i j
    simp only
    generalize arms l i j = x at *
    interval_cases x <;> norm_num
  · have := a1 i j
    simp only [false_iff, not_and]
    omega

instance {N : ℕ} (a : Fin N → ℤ) : Decidable (Par a) := by unfold Par; infer_instance
instance {N : ℕ} (a b : Fin N → ℤ) (c : ℤ) : Decidable (dot a b = c) := by
  unfold dot; infer_instance

theorem occurs_E8 : Occurs Name.E8.diagram :=
  occurs_E ![1,2,4] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem occurs_E7 : Occurs Name.E7.diagram :=
  occurs_E ![1,2,3] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem occurs_E6 : Occurs Name.E6.diagram :=
  occurs_E ![1,2,2] (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The simple roots of `F_4`, doubled. -/
def rootF : Fin 4 → Fin 4 → ℤ := ![![0,2,-2,0], ![0,0,2,-2], ![0,0,0,2], ![1,-1,-1,-1]]

/-- An element of the group `M` with the squared length `1` or `2`, doubled: it is `2a` with an
integer vector `a`, or all its coordinates are `±1`. -/
lemma F4_form {a : Fin 4 → ℤ} (hp : Par a) (hn : dot a a = 4 ∨ dot a a = 8) :
    (∃ a', a = (2:ℤ) • a' ∧ ((dot a a = 4 ∧ dot a' a' = 1) ∨ (dot a a = 8 ∧ dot a' a' = 2))) ∨
    (dot a a = 4 ∧ ∀ i, a i = 1 ∨ a i = -1) := by
  obtain ⟨p, a', h, rfl⟩ := par_form hp
  rcases h with rfl | rfl
  · left
    refine ⟨a', by funext i; simp, ?_⟩
    have := dot_halves 0 0 a' a'
    omega
  · right
    have h3 : ∀ i, 0 ≤ a' i * (a' i + 1) ∧ 2 ∣ a' i * (a' i + 1) := fun i => by
      refine ⟨?_, (Int.even_mul_succ_self _).two_dvd⟩
      rcases le_or_gt 0 (a' i) with h | h
      · positivity
      · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
    have e : dot (fun i => 1 + 2 * a' i) (fun i => 1 + 2 * a' i) =
        4 + 4 * ∑ i, a' i * (a' i + 1) := by
      simp only [dot, Fin.sum_univ_four]; ring
    have h4 : 2 ∣ ∑ i, a' i * (a' i + 1) := Finset.dvd_sum fun i _ => (h3 i).2
    have h5 : ∑ i, a' i * (a' i + 1) = 0 := by omega
    refine ⟨by omega, fun i => ?_⟩
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (h3 i).1).mp h5 i (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · left; simp only; omega
    · right; simp only; omega

lemma par_dot {N : ℕ} (hN : 2 ∣ (N : ℤ)) {a b : Fin N → ℤ} (ha : Par a) (hb : Par b) :
    2 ∣ dot a b := by
  obtain ⟨p, a', -, rfl⟩ := par_form ha
  obtain ⟨q, b', -, rfl⟩ := par_form hb
  rw [dot_halves]
  refine dvd_add (dvd_add (dvd_add (hN.mul_right _) ?_) ?_) ?_
  · exact ⟨p * ∑ i, b' i, by ring⟩
  · exact ⟨q * ∑ i, a' i, by ring⟩
  · exact ⟨2 * dot a' b', by ring⟩

/-- The diagram `F_4`. The roots are the vectors of the squared length `1` or `2` in the group
`M` of all vectors whose coordinates are all integers or all in `1/2 + ℤ`. -/
theorem occurs_F4 : Occurs Name.F4.diagram := by
  refine occurs_int (V := Fin 4) (N := 4) (c := 1/2) (by norm_num)
    {a | Par a ∧ (dot a a = 4 ∨ dot a a = 8)} (K := 8) (fun a ha => ?_) (fun a ha => ?_)
    (fun a ha b hb => ?_) (fun a ha b hb => ?_)
    rootF (by decide +kernel) ![8,3,2,1] (d := 2) (by norm_num) (by decide +kernel)
    (fun a ha => ⟨?_, ?_⟩) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) ?_ (wp_conn 3 1 2 (by norm_num))
  · rcases ha.2 with h | h <;> omega
  · rcases ha.2 with h | h <;> omega
  · -- `n(b, a)` is an integer
    have : ∃ k, 2 * dot b a = k * dot a a := by
      rcases ha.2 with h | h
      · obtain ⟨k, hk⟩ := par_dot (by norm_num) hb.1 ha.1
        exact ⟨k, by rw [h, hk]; ring⟩
      · rcases F4_form ha.1 ha.2 with ⟨a', rfl, ⟨h1, -⟩ | ⟨-, h2⟩⟩ | ⟨h1, -⟩
        · omega
        · have par : ∀ i j, (b i - b j) % 2 = 0 := fun i j => by
            rcases hb.1 with hb | hb <;> · have := hb i; have := hb j; omega
          have : 2 ∣ dot b a' := by
            obtain ⟨i, j, -, rfl | rfl | rfl⟩ := norm_two h2
            · rw [dot_sub, dot_sg, dot_sg]; have := par i j; omega
            · rw [dot_add, dot_sg, dot_sg]; have := par i j; omega
            · rw [← neg_one_smul ℤ (sg i + sg j), dot_smul, dot_add, dot_sg, dot_sg]
              have := par i j; omega
          obtain ⟨k, hk⟩ := this
          exact ⟨k, by rw [h, dot_smul, hk]; ring⟩
        · omega
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk, Par.sub ha.1 hb.1 k, by rw [dot_refl hk]; exact hb.2⟩
  · rcases ha.2 with h | h <;> rcases hb.2 with h' | h' <;> omega
  · -- the products with `v`
    rcases F4_form ha.1 ha.2 with ⟨a', rfl, ⟨-, h2⟩ | ⟨-, h2⟩⟩ | ⟨-, h1⟩
    · rw [dot_smul]
      obtain ⟨i, rfl | rfl⟩ := norm_one h2
      · rw [dot_sg]; revert i; decide
      · rw [← neg_one_smul ℤ (sg i), dot_smul, dot_sg]; revert i; decide
    · rw [dot_smul]
      have := dot_ne (w := ![8,3,2,1]) (by decide) (by decide) h2
      omega
    · have e : dot ![8,3,2,1] a = 8 * a 0 + 3 * a 1 + 2 * a 2 + a 3 := by
        simp [dot, Fin.sum_univ_four]
      rw [e]
      have := h1 0
      have := h1 1
      have := h1 2
      have := h1 3
      omega
  · -- they are integers
    obtain ⟨p, a', -, rfl⟩ := par_form ha.1
    exact ⟨7 * p + (8 * a' 0 + 3 * a' 1 + 2 * a' 2 + a' 3), by
      simp [dot, Fin.sum_univ_four]; ring⟩
  · simp only [Name.diagram, wdiag, ite_true]
    decide +kernel

/-- The diagram `G_2`: the system is the one of `grp.root-systems.rank-two`. -/
theorem occurs_G2 : Occurs Name.G2.diagram := by
  obtain ⟨v, hv, a, ha⟩ := RankTwo.G2_matrix
  have h := RankTwo.G2_root
  have e01 : n (a 0 : RankTwo.plane) (a 1) = -1 := by
    have := congrFun (congrFun ha 0) 1; simpa [cartan, RankTwo.mat] using this
  have e10 : n (a 1 : RankTwo.plane) (a 0) = -3 := by
    have := congrFun (congrFun ha 1) 0; simpa [cartan, RankTwo.mat] using this
  let b : Fin 2 ≃ simple RankTwo.G2 v := (Equiv.swap 0 1).trans a
  have b0 : b 0 = a 1 := by simp [b]
  have b1 : b 1 = a 0 := by simp [b]
  have hD : IsDiagram Name.G2.diagram b := by
    refine isDiagram_wp (N := 2) (c := 0) (w := 3) h hv (by norm_num) (by norm_num) b ?_ true ?_
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change _ = n (b 0 : RankTwo.plane) (b 1) * n (b 1 : RankTwo.plane) (b 0)
        rw [b0, b1, e01, e10]; norm_num [wp]
      · change _ = n (b 1 : RankTwo.plane) (b 0) * n (b 0 : RankTwo.plane) (b 1)
        rw [b0, b1, e01, e10]; norm_num [wp]
      · exact absurd rfl hij
    · change ‖(b 1 : RankTwo.plane)‖ < ‖(b 0 : RankTwo.plane)‖
      rw [b0, b1]
      have h1 := Angles.quotient (a 0 : RankTwo.plane) (a 1)
      rw [e01, e10] at h1
      have h2 := norm_pos_iff.mpr (h.ne_zero (simple_subset (a 0).2))
      have h3 := norm_nonneg (a 1 : RankTwo.plane)
      refine lt_of_pow_lt_pow_left₀ 2 h3 ?_
      nlinarith
  refine ⟨RankTwo.plane, inferInstance, inferInstance, RankTwo.G2, v, b, ?_, h,
    irreducible_of_conn h hv hD (wp_conn 1 0 3 (by norm_num)), hv, hD⟩
  exact ⟨b 0, 0, h.ne_zero (simple_subset (b 0).2)⟩

/-- `grp.root-systems.classification.proof`, part (b). -/
theorem part_b : ∀ t : Name, Occurs t.diagram
  | .A k => occurs_A k
  | .B k => occurs_B k
  | .C k => occurs_C k
  | .D k => occurs_D k
  | .E6 => occurs_E6
  | .E7 => occurs_E7
  | .E8 => occurs_E8
  | .F4 => occurs_F4
  | .G2 => occurs_G2

/-- `grp.root-systems.classification.proof`. (a) The Dynkin diagram of an irreducible root system of
rank at least `1` is on the list, for each choice of the positive roots. (b) Each diagram of the list
belongs to an irreducible root system. Moreover two systems with the same diagram are isomorphic. -/
theorem classification :
    (∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] (Φ : Set E) (v : E),
      IsRootSystem Φ → Irreducible Φ → Regular Φ v →
        ∃ (t : Name) (a : t.V ≃ simple Φ v), IsDiagram t.diagram a) ∧
    (∀ t : Name, Occurs t.diagram) ∧
    (∀ (E E' : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup E']
      [InnerProductSpace ℝ E'] (Φ : Set E) (v : E) (Φ' : Set E') (v' : E'), IsRootSystem Φ →
      Regular Φ v → IsRootSystem Φ' → Regular Φ' v' → ∀ (V : Type*) (D : Diagram V)
      (a : V ≃ simple Φ v) (a' : V ≃ simple Φ' v'), IsDiagram D a → IsDiagram D a' →
        Isomorphic Φ Φ') :=
  ⟨fun _ _ _ _ _ _ h hi hv => part_a h hv hi, part_b,
    fun _ _ _ _ _ _ _ _ _ _ h hv h' hv' _ _ _ _ hD hD' => determines h hv h' hv' hD hD'⟩

end Arche.Lessons.RootSystems.Classification
