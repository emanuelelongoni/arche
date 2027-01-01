import Arche.Lessons.Astra.GrpCrystalPatterns2.RoundBase

/-! Successive least coefficients produce an integral basis of length at most n. -/

namespace Arche.Lessons.Astra.GrpCrystalPatterns2.JordanLayers

open Module Matrix Shared RoundBase
open scoped Classical
noncomputable section

variable {n : ℕ}

private theorem unit_basis {T : OrthCoords n}
    (h : Submodule.span ℝ (unitPoints T) = ⊤) :
    ∃ b : Basis (Fin n) ℝ (Vec n), ∀ i, b i ∈ unitPoints T := by
  obtain ⟨s, hs, eq, li⟩ := exists_linearIndependent ℝ (unitPoints T)
  let b := Basis.mk li (by
    rw [← h, ← eq]
    exact Submodule.span_mono (by simp))
  let : Fintype s := li.setFinite.fintype
  have card : Fintype.card s = n := by
    rw [← finrank_eq_card_basis b]
    simp [Vec]
  let e := Fintype.equivFinOfCardEq card
  refine ⟨b.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply]
  unfold b
  rw [Basis.coe_mk]
  exact hs (e.symm i).property

private abbrev lattice (n : ℕ) :=
  Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin n)))

private theorem integral {x : Vec n} (hx : x ∈ lattice n) : ∃ z, embedZ z = x := by
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  refine ⟨z, ?_⟩
  ext j
  simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, embedZ]

variable (b : Basis (Fin n) ℝ (Vec n))

/-- The layer indexed by j consists of integer vectors supported up through j
in the real unit basis. Only their lower coefficients will be reduced. -/
private structure Layer (j : Fin n) (x : Vec n) : Prop where
  mem : x ∈ lattice n
  after : ∀ i, j < i → b.equivFun x i = 0

private def reduced (j : Fin n) : Set (Vec n) :=
  {x | Layer b j x ∧ 0 < b.equivFun x j ∧ b.equivFun x j ≤ 1 ∧
    ∀ i, i < j → 0 ≤ b.equivFun x i ∧ b.equivFun x i < 1}

private theorem box {j : Fin n} {x : Vec n} (hx : x ∈ reduced b j) (i : Fin n) :
    0 ≤ b.equivFun x i ∧ b.equivFun x i ≤ 1 := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ⟨(hx.2.2.2 i hij).1, (hx.2.2.2 i hij).2.le⟩
  · exact ⟨hx.2.1.le, hx.2.2.1⟩
  · simp [hx.1.after i hij]

private theorem short {T : OrthCoords n} (hb : ∀ i, b i ∈ unitPoints T)
    {j : Fin n} {x : Vec n} (hx : x ∈ reduced b j) : ‖T x‖ ≤ n := by
  conv_lhs => rw [← b.sum_equivFun x, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have hi : ‖T (b i)‖ ^ 2 = 1 := (hb i).2
      have eq : ‖T (b i)‖ = 1 := by nlinarith [norm_nonneg (T (b i))]
      rw [map_smul, norm_smul, eq, mul_one, Real.norm_eq_abs, abs_of_nonneg (box b hx i).1]
      exact (box b hx i).2
    _ = n := by simp

private theorem finite {T : OrthCoords n} (hb : ∀ i, b i ∈ unitPoints T)
    (j : Fin n) : (reduced b j).Finite := by
  apply ((finite_ball T n).image embedZ).subset
  intro x hx
  obtain ⟨z, rfl⟩ := integral hx.1.mem
  exact ⟨z, short b hb hx, rfl⟩

private theorem basis_mem (hb : ∀ i, b i ∈ lattice n) (j : Fin n) :
    b j ∈ reduced b j := by
  refine ⟨⟨hb j, fun i hi => ?_⟩, ?_, ?_, fun i hi => ?_⟩
  · simp [Basis.equivFun_self, hi.ne]
  · simp [Basis.equivFun_self]
  · simp [Basis.equivFun_self]
  · simp [Basis.equivFun_self, hi.ne']

/-- Reduce the coordinates strictly before j, preserving the j-th one. -/
private theorem reduce (hb : ∀ i, b i ∈ lattice n) {j : Fin n} {x : Vec n}
    (hx : Layer b j x) (hpos : 0 < b.equivFun x j) (hle : b.equivFun x j ≤ 1) :
    ∃ y ∈ reduced b j, b.equivFun y j = b.equivFun x j := by
  let k (i : Fin n) : ℤ := if i < j then ⌊b.equivFun x i⌋ else 0
  let y := x - ∑ i, k i • b i
  have cy (i : Fin n) : b.equivFun y i = b.equivFun x i - k i := by
    simp only [y, map_sub, map_sum, map_zsmul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply,
      Basis.equivFun_self]
    simp
  have e : b.equivFun y j = b.equivFun x j := by simp [cy, k]
  refine ⟨y, ⟨⟨?_, ?_⟩, e.symm ▸ hpos, e.symm ▸ hle, ?_⟩, e⟩
  · exact (lattice n).sub_mem hx.mem
      ((lattice n).sum_mem fun i _ => (lattice n).smul_mem (k i) (hb i))
  · intro i hi
    simp [cy, hx.after i hi, k, hi.not_gt]
  · intro i hi
    rw [cy, show k i = ⌊b.equivFun x i⌋ by simp [k, hi]]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

private theorem least {T : OrthCoords n} (hb : ∀ i, b i ∈ unitPoints T) (j : Fin n) :
    ∃ w ∈ reduced b j, ∀ x, Layer b j x → 0 < b.equivFun x j →
      b.equivFun w j ≤ b.equivFun x j := by
  have hi (i) : b i ∈ lattice n := by
    obtain ⟨z, hz⟩ := (hb i).1
    rw [← hz]
    exact embedZ_mem z
  obtain ⟨w, hw, hmin⟩ := Set.exists_min_image (reduced b j) (fun x => b.equivFun x j)
    (finite b hb j) ⟨b j, basis_mem b hi j⟩
  refine ⟨w, hw, fun x hx hpos => ?_⟩
  by_cases hle : b.equivFun x j ≤ 1
  · obtain ⟨y, hy, eq⟩ := reduce b hi hx hpos hle
    exact (hmin y hy).trans_eq eq
  · exact hw.2.2.1.trans (le_of_not_ge hle)

/-- Division by the least positive coefficient removes one layer. This handles
negative coefficients as well, since the quotient is rounded down. -/
private theorem descend {j : Fin n} {w x : Vec n} (hw : w ∈ reduced b j)
    (hmin : ∀ y, Layer b j y → 0 < b.equivFun y j → b.equivFun w j ≤ b.equivFun y j)
    (hx : Layer b j x) :
    ∃ k : ℤ, (x - k • w) ∈ lattice n ∧ ∀ i, j ≤ i → b.equivFun (x - k • w) i = 0 := by
  let k := ⌊b.equivFun x j / b.equivFun w j⌋
  let y := x - k • w
  have cy (i : Fin n) : b.equivFun y i = b.equivFun x i - k * b.equivFun w i := by
    rw [show y = x - k • w from rfl, map_sub, map_zsmul, Pi.sub_apply, Pi.smul_apply,
      zsmul_eq_mul]
  have hy : Layer b j y := by
    refine ⟨(lattice n).sub_mem hx.mem ((lattice n).smul_mem k hw.1.mem), fun i hi => ?_⟩
    rw [cy, hx.after i hi, hw.1.after i hi, mul_zero, sub_zero]
  refine ⟨k, hy.mem, fun i hi => ?_⟩
  rcases hi.eq_or_lt with h | hgt
  · subst i
    have hlo := (le_div_iff₀ hw.2.1).mp
      (Int.floor_le (b.equivFun x j / b.equivFun w j))
    have hhi := (div_lt_iff₀ hw.2.1).mp
      (Int.lt_floor_add_one (b.equivFun x j / b.equivFun w j))
    change b.equivFun y j = 0
    change (k : ℝ) * b.equivFun w j ≤ _ at hlo
    change _ < ((k : ℝ) + 1) * b.equivFun w j at hhi
    by_contra he
    have hp : 0 < b.equivFun y j :=
      lt_of_le_of_ne (by rw [cy]; exact sub_nonneg.mpr hlo) (Ne.symm he)
    linarith only [hmin y hy hp, hhi, cy j]
  · exact hy.after i hgt

private theorem generates (w : Fin n → Vec n) (hw : ∀ j, w j ∈ reduced b j ∧
    ∀ x, Layer b j x → 0 < b.equivFun x j → b.equivFun (w j) j ≤ b.equivFun x j) :
    lattice n ≤ Submodule.span ℤ (Set.range w) := by
  let L := Submodule.span ℤ (Set.range w)
  have gen (r : ℕ) (hr : r ≤ n) (x : Vec n) (hx : x ∈ lattice n)
      (hs : ∀ i : Fin n, r ≤ i.val → b.equivFun x i = 0) : x ∈ L := by
    induction r generalizing x with
    | zero =>
      have hz : x = 0 := by
        apply b.equivFun.injective
        rw [map_zero]
        exact funext fun i => hs i (Nat.zero_le _)
      rw [hz]
      exact L.zero_mem
    | succ r ih =>
      let j : Fin n := ⟨r, hr⟩
      have layer : Layer b j x := ⟨hx, fun i hi => hs i hi⟩
      obtain ⟨k, hk, hs'⟩ := descend b (hw j).1 (hw j).2 layer
      have hy := ih (Nat.le_of_succ_le hr) _ hk hs'
      have hkw := L.smul_mem k (Submodule.subset_span (Set.mem_range_self (f := w) j))
      simpa using L.add_mem hy hkw
  exact fun x hx => gen n le_rfl x hx fun i hi => (i.isLt.not_ge hi).elim

/-- Generation gives an integral right inverse, by taking the coefficients
of each standard unit vector. Since the matrix is square this is its inverse. -/
private theorem unimodular (w : Fin n → Vec n) (hw : ∀ i, w i ∈ lattice n)
    (hg : lattice n ≤ Submodule.span ℤ (Set.range w)) :
    ∃ U : IntGL n, ∀ j, embedZ ((U : Matrix (Fin n) (Fin n) ℤ).col j) = w j := by
  choose z hz using fun j => integral (hw j)
  have gen (j : Fin n) : ∃ v : ZVec n, ∑ i, v i • w i = Pi.basisFun ℝ (Fin n) j :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (hg (Submodule.subset_span (Set.mem_range_self j)))
  choose v hv using gen
  let A := Matrix.of fun i j => z j i
  let D := Matrix.of fun i j => v j i
  have inv : A * D = 1 := by
    ext i j
    apply Int.cast_injective (α := ℝ)
    have h := congrFun (hv j) i
    simp only [← hz, Finset.sum_apply, zsmul_eq_mul] at h
    simpa [A, D, Matrix.mul_apply, Matrix.one_apply, Pi.basisFun_apply, Pi.single_apply,
      embedZ, mul_comm] using h
  exact ⟨⟨A, D, inv, mul_eq_one_comm.mp inv⟩, hz⟩

/-- Step 1 of the integral conjugacy bound. The columns form a basis over ℤ
and each has length at most n for the given round form. -/
theorem short_basis {T : OrthCoords n} (h : Submodule.span ℝ (unitPoints T) = ⊤) :
    ∃ U : IntGL n, ∀ j, ‖T (embedZ ((U : Matrix (Fin n) (Fin n) ℤ).col j))‖ ≤ n := by
  obtain ⟨b, hb⟩ := unit_basis h
  choose w hw using least b hb
  obtain ⟨U, hU⟩ := unimodular w (fun j => (hw j).1.1.mem) (generates b w hw)
  refine ⟨U, fun j => ?_⟩
  rw [hU j]
  exact short b hb (hw j).1

end

end Arche.Lessons.Astra.GrpCrystalPatterns2.JordanLayers
