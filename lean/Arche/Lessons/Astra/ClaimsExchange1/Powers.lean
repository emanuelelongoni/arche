import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! The same nonnegative table, sorted by bases, exponents, then primitive roots. -/
namespace Arche.Lessons.Astra.ClaimsExchange1.Powers
open Filter Topology Finset

private noncomputable def piece (p : ℕ × ℕ) : ℝ := 1 / ((p.1 : ℝ) + 2) ^ (p.2 + 2)

private theorem geometric (m : ℝ) (hm : 1 < m) (s : ℕ) :
    HasSum (fun k : ℕ => 1 / m ^ (k + s)) ((1 / m) ^ s * (1 - 1 / m)⁻¹) := by
  have hp : 0 < m := by linarith
  have h : |1 / m| < 1 := by rw [abs_of_pos (by positivity), div_lt_one hp]; exact hm
  convert (hasSum_geometric_of_abs_lt_one h).mul_left ((1 / m) ^ s) using 1
  funext k
  rw [← pow_add, add_comm s, one_div_pow]

private theorem table : HasSum piece 1 := by
  let r (m : ℕ) : ℝ := 1 / (m + 1 : ℝ) - 1 / (m + 2 : ℝ)
  have row (m : ℕ) : HasSum (fun k => piece (m,k)) (r m) := by
    have hm : 1 < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have key : 1 - 1 / ((m : ℝ) + 2) = (m + 1) / (m + 2) := by field_simp; ring
    change HasSum (fun k : ℕ => 1 / ((m : ℝ) + 2) ^ (k + 2)) (r m)
    convert geometric _ hm 2 using 1
    dsimp [r]
    rw [key]
    field_simp
    ring
  have total : HasSum r 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (f := r) (fun m => sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (by linarith))) 1).mpr
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rw [sub_zero] at h
    refine h.congr fun n => ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ← ih]
      dsimp [r]
      push_cast
      ring
  have ht : Summable piece := by
    apply (summable_prod_of_nonneg (f := piece) (fun p => by unfold piece; positivity)).mpr
    refine ⟨fun m => (row m).summable, ?_⟩
    convert total.summable using 1
    exact funext fun m => (row m).tsum_eq
  rw [← (ht.hasSum.prod_fiberwise row).unique total]
  exact ht.hasSum

/-- Both indices begin at two. Each inner sum exists, and their sum by exponents is one. -/
theorem stick_of_powers :
    (∀ k : ℕ, Summable (fun m : ℕ => 1 / ((m : ℝ) + 2) ^ (k + 2))) ∧
    HasSum (fun k : ℕ => ∑' m : ℕ, 1 / ((m : ℝ) + 2) ^ (k + 2)) 1 := by
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr table
  exact ⟨h.summable.prod_factor, h.prod_fiberwise (fun k => (h.summable.prod_factor k).hasSum)⟩

private abbrev Root := {r : ℕ // 2 ≤ r ∧ ∀ c i : ℕ, r = c ^ i → i = 1}

private theorem base_ge {c i : ℕ} (h : 2 ≤ c ^ i) : 2 ≤ c := by
  by_contra! h'
  interval_cases c
  · cases i <;> simp at h
  · simp at h

private theorem root_exists (m : ℕ) (hm : 2 ≤ m) :
    ∃ (r : Root) (i : ℕ), 1 ≤ i ∧ m = r.val ^ i := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases h : ∀ c i : ℕ, m = c ^ i → i = 1
    · exact ⟨⟨m,hm,h⟩, 1, le_rfl, (pow_one _).symm⟩
    push Not at h
    obtain ⟨c, i, rfl, hi⟩ := h
    have hc := base_ge hm
    have h2 : 1 < i := by
      have : i ≠ 0 := by rintro rfl; simp at hm
      omega
    have lt : c < c ^ i := by simpa using Nat.pow_lt_pow_right (a := c) hc h2
    obtain ⟨r,j,hj,rfl⟩ := ih c lt hc
    exact ⟨r, j*i, Nat.mul_pos hj (by omega), (pow_mul _ _ _).symm⟩

private theorem unique {r s : Root} {i j : ℕ} (hi : 1 ≤ i) (h : r.val ^ i = s.val ^ j) :
    r = s ∧ i = j := by
  obtain ⟨c,hr,hs⟩ := Nat.exists_eq_pow_of_pow_eq_pow (.inl (by omega)) h
  rw [r.property.2 _ _ hr, pow_one] at hr
  rw [s.property.2 _ _ hs, pow_one] at hs
  have he : r = s := Subtype.ext (hr.trans hs.symm)
  subst s
  exact ⟨rfl, Nat.pow_right_injective r.property.1 h⟩

private theorem big (r : Root) (i : ℕ) : 2 ≤ r.val ^ (i + 1) := by
  change 1 < r.val ^ (i + 1)
  simpa only [pow_zero] using Nat.pow_lt_pow_right (a := r.val) r.property.1 (show 0 < i + 1 by omega)

private noncomputable def bases : Root × ℕ ≃ ℕ :=
  Equiv.ofBijective (fun p => p.1.val ^ (p.2 + 1) - 2) (by
    constructor
    · rintro ⟨r,i⟩ ⟨s,j⟩ h
      change r.val ^ (i+1) - 2 = s.val ^ (j+1) - 2 at h
      have he : r.val ^ (i+1) = s.val ^ (j+1) := by
        have := big r i
        have := big s j
        omega
      obtain ⟨rfl, hij⟩ := unique (by omega) he
      exact Prod.ext rfl (Nat.succ.inj hij)
    · intro n
      obtain ⟨r,i,hi,h⟩ := root_exists (n+2) (by omega)
      refine ⟨(r,i-1), ?_⟩
      dsimp
      rw [Nat.sub_add_cancel hi, ← h, Nat.add_sub_cancel])

/-- Numbers rather than representations, so 64 for example occurs only once. -/
abbrev Perfect := {q : ℕ // ∃ m k : ℕ, 2 ≤ m ∧ 2 ≤ k ∧ q = m ^ k}

private noncomputable def powers : Root × ℕ ≃ Perfect :=
  Equiv.ofBijective (fun p => (⟨p.1.val ^ (p.2 + 2), p.1.val, p.2 + 2,
    p.1.property.1, by omega, rfl⟩ : Perfect)) (by
    constructor
    · rintro ⟨r,i⟩ ⟨s,j⟩ h
      have he : r.val ^ (i+2) = s.val ^ (j+2) := congrArg Subtype.val h
      obtain ⟨rfl, hij⟩ := unique (by omega) he
      exact Prod.ext rfl (Nat.add_right_cancel hij)
    · rintro ⟨q,m,k,hm,hk,rfl⟩
      obtain ⟨r,i,hi,rfl⟩ := root_exists m hm
      have h : 2 ≤ i*k := hk.trans (Nat.le_mul_of_pos_left _ hi)
      refine ⟨(r,i*k-2), Subtype.ext ?_⟩
      dsimp
      rw [Nat.sub_add_cancel h, pow_mul])

/-- Switch the two exponents of the primitive root, then sum the geometric rows. -/
theorem perfect_powers : HasSum (fun q : Perfect => 1 / ((q.val : ℝ) - 1)) 1 := by
  let swap : (Root × ℕ) × ℕ ≃ (Root × ℕ) × ℕ :=
    (Equiv.prodAssoc _ _ _).trans
      ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm _ _)).trans (Equiv.prodAssoc _ _ _).symm)
  let f (p : Perfect × ℕ) := 1 / (p.1.val : ℝ) ^ (p.2 + 1)
  have hf : HasSum f 1 := by
    apply (Equiv.prodCongr powers (Equiv.refl ℕ)).hasSum_iff.mp
    have h := (swap.trans (Equiv.prodCongr bases (Equiv.refl ℕ))).hasSum_iff.mpr table
    convert h using 1
    funext p
    obtain ⟨⟨r,i⟩,j⟩ := p
    change 1 / ((↑(r.val ^ (i + 2)) : ℝ) ^ (j + 1)) =
      1 / (((↑(r.val ^ (j + 1) - 2) : ℝ) + 2) ^ (i + 2))
    rw [Nat.cast_sub (big r j)]
    push_cast
    rw [sub_add_cancel, ← pow_mul, ← pow_mul, mul_comm (i+2)]
  apply hf.prod_fiberwise
  intro q
  have hq : 1 < (q.val : ℝ) := by
    obtain ⟨m,k,hm,hk,h⟩ := q.property
    rw [h]
    exact_mod_cast (show 1 < m ^ k by simpa only [pow_zero] using Nat.pow_lt_pow_right (a := m) hm (show 0 < k by omega))
  change HasSum (fun j : ℕ => 1 / (q.val : ℝ) ^ (j + 1)) _
  convert geometric _ hq 1 using 1
  have hp : (0 : ℝ) < q.val := by linarith
  have h1 : 1 - 1 / (q.val : ℝ) = (q.val - 1 : ℝ) / q.val := by field_simp
  rw [h1, pow_one, inv_div]
  field_simp

end Arche.Lessons.Astra.ClaimsExchange1.Powers
