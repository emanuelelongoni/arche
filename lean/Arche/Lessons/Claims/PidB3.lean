import Mathlib

/-!
Certificates for the smaller claims of the reading `dev.mod.grid.bases.four-and-six`
("Does a subspace still have a basis?") and of its drills.
-/

namespace Arche.Lessons.Claims.PidB3

open Submodule Polynomial

/-! ### Helpers on the plane -/

/-- Two vectors of the plane are a basis of `N`. -/
def IsBasisOf (u v : ℤ × ℤ) (N : Submodule ℤ (ℤ × ℤ)) : Prop :=
  LinearIndependent ℤ ![u, v] ∧ span ℤ {u, v} = N

/-- The determinant of two vectors of the plane. -/
def det2 (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

theorem indep_of_det {u v : ℤ × ℤ} (h : det2 u v ≠ 0) : LinearIndependent ℤ ![u, v] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg Prod.fst hst
  have h2 := congrArg Prod.snd hst
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at h1
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at h2
  have hs : s * det2 u v = 0 := by
    unfold det2; linear_combination v.2 * h1 - v.1 * h2
  have ht : t * det2 u v = 0 := by
    unfold det2; linear_combination u.1 * h2 - u.2 * h1
  exact ⟨(mul_eq_zero.1 hs).resolve_right h, (mul_eq_zero.1 ht).resolve_right h⟩

/-- A combination `s • u + t • v = x` puts `x` in the span of `u, v`. -/
theorem mem_pair {u v x : ℤ × ℤ} (s t : ℤ) (h1 : s * u.1 + t * v.1 = x.1)
    (h2 : s * u.2 + t * v.2 = x.2) : x ∈ span ℤ {u, v} := by
  rw [mem_span_pair]
  exact ⟨s, t, Prod.ext (by simpa using h1) (by simpa using h2)⟩

/-! ### m1 -/

/-- m1: the sums of multiples of `(3,2)`, `(1,4)`, `(5,6)` have the basis `(1,0), (3,2)`. -/
theorem m1 : IsBasisOf (1, 0) (3, 2) (span ℤ {(3, 2), (1, 4), (5, 6)}) := by
  refine ⟨indep_of_det (by decide), le_antisymm ?_ ?_⟩
  · have a : ((3, 2) : ℤ × ℤ) ∈ span ℤ {((3, 2) : ℤ × ℤ), (1, 4), (5, 6)} :=
      subset_span (by simp)
    have b : ((1, 4) : ℤ × ℤ) ∈ span ℤ {((3, 2) : ℤ × ℤ), (1, 4), (5, 6)} :=
      subset_span (by simp)
    have c : ((5, 6) : ℤ × ℤ) ∈ span ℤ {((3, 2) : ℤ × ℤ), (1, 4), (5, 6)} :=
      subset_span (by simp)
    rw [span_le]
    rintro x (rfl | rfl)
    · have h : ((1, 0) : ℤ × ℤ) = (5, 6) - (1, 4) - (3, 2) := by decide
      rw [SetLike.mem_coe, h]
      exact sub_mem (sub_mem c b) a
    · exact a
  · rw [span_le]
    rintro x (rfl | rfl | rfl)
    · exact mem_pair 0 1 (by decide) (by decide)
    · exact mem_pair (-5) 2 (by decide) (by decide)
    · exact mem_pair (-4) 3 (by decide) (by decide)

/-! ### m2 -/

section M2

variable {ι : Type*} [Fintype ι] (g : ι → ℤ × ℤ)

/-- m2: `N`, the sums of multiples of finitely many vectors not all on one line through `0`, has
exactly one basis `(a,0), (b,c)` with `a, c ≥ 1` and `0 ≤ b < a`; `c` is the gcd of the second
coordinates and `ac` the gcd of the determinants of all pairs of generators. -/
theorem m2 (hg : ¬ ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ i, α * (g i).1 + β * (g i).2 = 0) :
    (∃! t : ℤ × ℤ × ℤ, 1 ≤ t.1 ∧ 1 ≤ t.2.2 ∧ 0 ≤ t.2.1 ∧ t.2.1 < t.1 ∧
      IsBasisOf (t.1, 0) (t.2.1, t.2.2) (span ℤ (Set.range g))) ∧
    ∀ a b c : ℤ, 1 ≤ a → 1 ≤ c → 0 ≤ b → b < a →
      IsBasisOf (a, 0) (b, c) (span ℤ (Set.range g)) →
      c = Finset.univ.gcd (fun i => (g i).2) ∧
      a * c = Finset.univ.gcd (fun p : ι × ι => det2 (g p.1) (g p.2)) := by
  set N := span ℤ (Set.range g) with hN
  have hmem : ∀ i, g i ∈ N := fun i => subset_span ⟨i, rfl⟩
  have key : ∀ a b c : ℤ, 1 ≤ a → 1 ≤ c → IsBasisOf (a, 0) (b, c) N →
      c = Finset.univ.gcd (fun i => (g i).2) ∧
      a * c = Finset.univ.gcd (fun p : ι × ι => det2 (g p.1) (g p.2)) := by
    intro a b c ha hc hB
    have hco : ∀ i, ∃ m n : ℤ, m * a + n * b = (g i).1 ∧ n * c = (g i).2 := by
      intro i
      have := hmem i
      rw [← hB.2, mem_span_pair] at this
      obtain ⟨m, n, h⟩ := this
      exact ⟨m, n, by simpa using congrArg Prod.fst h, by simpa using congrArg Prod.snd h⟩
    have haN : ((a, 0) : ℤ × ℤ) ∈ N := hB.2 ▸ subset_span (by simp)
    have hbN : ((b, c) : ℤ × ℤ) ∈ N := hB.2 ▸ subset_span (by simp)
    obtain ⟨μ, hμ⟩ := (mem_span_range_iff_exists_fun ℤ).1 haN
    obtain ⟨ν, hν⟩ := (mem_span_range_iff_exists_fun ℤ).1 hbN
    have hμ1 : ∑ i, μ i * (g i).1 = a := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hμ
    have hμ2 : ∑ i, μ i * (g i).2 = 0 := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hμ
    have hν1 : ∑ i, ν i * (g i).1 = b := by
      simpa [Prod.fst_sum] using congrArg Prod.fst hν
    have hν2 : ∑ i, ν i * (g i).2 = c := by
      simpa [Prod.snd_sum] using congrArg Prod.snd hν
    constructor
    · refine Int.dvd_antisymm (by omega) (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
        (Finset.dvd_gcd fun i _ => ?_) ?_
      · obtain ⟨m, n, _, h⟩ := hco i
        exact ⟨n, by rw [← h]; ring⟩
      · rw [← hν2]
        exact Finset.dvd_sum fun i _ =>
          dvd_mul_of_dvd_right (Finset.gcd_dvd (Finset.mem_univ i)) _
    · refine Int.dvd_antisymm (mul_nonneg (by omega) (by omega))
        (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
        (Finset.dvd_gcd fun p _ => ?_) ?_
      · obtain ⟨m, n, h1, h2⟩ := hco p.1
        obtain ⟨m', n', h1', h2'⟩ := hco p.2
        exact ⟨m * n' - n * m', by unfold det2; rw [← h1, ← h2, ← h1', ← h2']; ring⟩
      · have hdet : a * c = ∑ i, ∑ j, μ i * ν j * det2 (g i) (g j) := by
          have e : ∑ i, ∑ j, μ i * ν j * det2 (g i) (g j)
              = (∑ i, μ i * (g i).1) * (∑ j, ν j * (g j).2)
              - (∑ i, μ i * (g i).2) * (∑ j, ν j * (g j).1) := by
            rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            unfold det2; ring
          rw [e, hμ1, hμ2, hν2]; ring
        rw [hdet]
        exact Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
          dvd_mul_of_dvd_right
            (Finset.gcd_dvd (f := fun p : ι × ι => det2 (g p.1) (g p.2))
              (Finset.mem_univ (i, j))) _
  refine ⟨?_, fun a b c ha hc _ _ h => key a b c ha hc h⟩
  -- some determinant is not zero
  have hdet : ∃ i j, det2 (g i) (g j) ≠ 0 := by
    by_contra h
    push Not at h
    apply hg
    by_cases h0 : ∀ i, g i = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, fun i => by simp [h0 i]⟩
    · push Not at h0
      obtain ⟨k, hk⟩ := h0
      refine ⟨(g k).2, -(g k).1, ?_, fun i => ?_⟩
      · by_contra hc
        push Not at hc
        exact hk (Prod.ext (neg_eq_zero.1 hc.2) hc.1)
      · have := h i k
        unfold det2 at this
        linear_combination this
  -- the second coordinates
  set J : Ideal ℤ := N.map (LinearMap.snd ℤ ℤ ℤ) with hJ
  set K : Ideal ℤ := N.comap (LinearMap.inl ℤ ℤ ℤ) with hK
  obtain ⟨c₀, hc₀⟩ := (IsPrincipalIdealRing.principal J).principal
  obtain ⟨a₀, ha₀⟩ := (IsPrincipalIdealRing.principal K).principal
  set c : ℤ := |c₀| with hcdef
  set a : ℤ := |a₀| with hadef
  have hcJ : J = Ideal.span {c} := by
    rw [hc₀, hcdef]; exact (Ideal.span_singleton_abs c₀).symm
  have haK : K = Ideal.span {a} := by
    rw [ha₀, hadef]; exact (Ideal.span_singleton_abs a₀).symm
  have hc0 : c ≠ 0 := by
    intro h0
    apply hg
    refine ⟨0, 1, Or.inr one_ne_zero, fun i => ?_⟩
    have : (g i).2 ∈ J := ⟨g i, hmem i, rfl⟩
    rw [hcJ, h0, Ideal.mem_span_singleton, zero_dvd_iff] at this
    simp [this]
  have ha0 : a ≠ 0 := by
    intro h0
    obtain ⟨i, j, hij⟩ := hdet
    have : det2 (g i) (g j) ∈ K := by
      show ((det2 (g i) (g j), 0) : ℤ × ℤ) ∈ N
      have e : ((det2 (g i) (g j), 0) : ℤ × ℤ) = (g j).2 • g i - (g i).2 • g j := by
        unfold det2
        ext <;> simp <;> ring
      rw [e]
      exact sub_mem (N.smul_mem _ (hmem i)) (N.smul_mem _ (hmem j))
    rw [haK, h0, Ideal.mem_span_singleton, zero_dvd_iff] at this
    exact hij this
  have hapos : 1 ≤ a := by have := abs_nonneg a₀; omega
  have hcpos : 1 ≤ c := by have := abs_nonneg c₀; omega
  have hcmem : c ∈ J := by rw [hcJ]; exact Ideal.mem_span_singleton_self c
  obtain ⟨y, hyN, hy⟩ := hcmem
  have hy' : y.2 = c := hy
  have haN : ((a, 0) : ℤ × ℤ) ∈ N := by
    have : a ∈ K := by rw [haK]; exact Ideal.mem_span_singleton_self a
    exact this
  set b : ℤ := y.1 % a with hb
  have hbN : ((b, c) : ℤ × ℤ) ∈ N := by
    have e : ((b, c) : ℤ × ℤ) = y - (y.1 / a) • (a, 0) := by
      ext
      · simp [hb, Int.emod_def, mul_comm]
      · simp [hy']
    rw [e]
    exact sub_mem hyN (N.smul_mem _ haN)
  have hb0 : 0 ≤ b := Int.emod_nonneg _ ha0
  have hba : b < a := Int.emod_lt_of_pos _ (by omega)
  have hind : ∀ b' : ℤ, LinearIndependent ℤ ![((a, 0) : ℤ × ℤ), (b', c)] := fun b' =>
    indep_of_det (by simpa [det2] using ⟨ha0, hc0⟩)
  have hspan : span ℤ {((a, 0) : ℤ × ℤ), (b, c)} = N := by
    apply le_antisymm
    · rw [span_le]
      rintro x (rfl | rfl)
      · exact haN
      · exact hbN
    · intro x hx
      have h2 : x.2 ∈ J := ⟨x, hx, rfl⟩
      rw [hcJ, Ideal.mem_span_singleton] at h2
      obtain ⟨n, hn⟩ := h2
      have h1 : x.1 - n * b ∈ K := by
        show ((x.1 - n * b, 0) : ℤ × ℤ) ∈ N
        have e : ((x.1 - n * b, 0) : ℤ × ℤ) = x - n • (b, c) := by
          ext
          · simp
          · simp [hn, mul_comm]
        rw [e]
        exact sub_mem hx (N.smul_mem _ hbN)
      rw [haK, Ideal.mem_span_singleton] at h1
      obtain ⟨m, hm⟩ := h1
      refine mem_pair m n ?_ ?_
      · show m * a + n * b = x.1
        linear_combination -hm
      · show m * 0 + n * c = x.2
        rw [hn]; ring
  refine ⟨(a, b, c), ⟨hapos, hcpos, hb0, hba, hind b, hspan⟩, ?_⟩
  rintro ⟨a', b', c'⟩ ⟨ha', hc', hb', hba', hB'⟩
  simp only at ha' hc' hb' hba' hB'
  have k1 := key a b c hapos hcpos ⟨hind b, hspan⟩
  have k2 := key a' b' c' ha' hc' hB'
  have ec : c' = c := k2.1.trans k1.1.symm
  have ea : a' = a := by
    have : a' * c' = a * c := k2.2.trans k1.2.symm
    rw [ec] at this
    exact mul_right_cancel₀ hc0 this
  have eb : b' = b := by
    have hb'N : ((b', c') : ℤ × ℤ) ∈ N := hB'.2 ▸ subset_span (by simp)
    have : b' - b ∈ K := by
      show ((b' - b, 0) : ℤ × ℤ) ∈ N
      have e : ((b' - b, 0) : ℤ × ℤ) = (b', c') - (b, c) := by
        ext
        · simp
        · simp [ec]
      rw [e]
      exact sub_mem hb'N hbN
    rw [haK, Ideal.mem_span_singleton] at this
    have h0 : b' - b = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd this ?_
      rw [abs_lt]; omega
    omega
  rw [ea, eb, ec]

end M2

/-! ### Drills on the plane -/

/-- dev.mod.grid.bases.four-and-six/lowest-row: the answer `(8, 6, 3)` is the only basis of the
asked form, and the steps of the explanation. -/
theorem lowest_row :
    (∀ a b c : ℤ, (1 ≤ a ∧ 1 ≤ c ∧ 0 ≤ b ∧ b < a ∧
        IsBasisOf (a, 0) (b, c) (span ℤ {(4, 6), (2, 9)})) ↔ (a = 8 ∧ b = 6 ∧ c = 3)) ∧
    (∀ k : ℤ, (∃ x ∈ span ℤ {((4, 6) : ℤ × ℤ), (2, 9)}, x.2 = k) ↔ 3 ∣ k) ∧
    ((2, 9) - (4, 6) = ((-2, 3) : ℤ × ℤ)) ∧
    ((4, 6) - (2 : ℤ) • (-2, 3) = ((8, 0) : ℤ × ℤ)) ∧
    ((2, 9) - (3 : ℤ) • (-2, 3) = ((8, 0) : ℤ × ℤ)) := by
  have h846 : IsBasisOf (8, 0) (6, 3) (span ℤ {(4, 6), (2, 9)}) := by
    refine ⟨indep_of_det (by decide), le_antisymm ?_ ?_⟩
    · rw [span_le]
      rintro x (rfl | rfl)
      · exact mem_pair 3 (-2) (by decide) (by decide)
      · exact mem_pair 2 (-1) (by decide) (by decide)
    · rw [span_le]
      rintro x (rfl | rfl)
      · exact mem_pair (-1) 2 (by decide) (by decide)
      · exact mem_pair (-2) 3 (by decide) (by decide)
  refine ⟨fun a b c => ⟨?_, ?_⟩, fun k => ⟨?_, ?_⟩, by decide, by decide, by decide⟩
  · rintro ⟨ha, hc, hb, hba, hB⟩
    have hr : Set.range ![((4, 6) : ℤ × ℤ), (2, 9)] = {(4, 6), (2, 9)} := by
      simp [Set.pair_comm]
    have hg : ¬ ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ i, α * (![((4, 6) : ℤ × ℤ), (2, 9)] i).1
          + β * (![((4, 6) : ℤ × ℤ), (2, 9)] i).2 = 0 := by
      rintro ⟨α, β, h, hi⟩
      have h0 := hi 0
      have h1 := hi 1
      simp at h0 h1
      omega
    have huniq := (m2 _ hg).1
    rw [hr] at huniq
    have := huniq.unique (y₁ := (a, b, c)) (y₂ := (8, 6, 3)) ⟨ha, hc, hb, hba, hB⟩
      ⟨by decide, by decide, by decide, by decide, h846⟩
    simpa using this
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨by decide, by decide, by decide, by decide, h846⟩
  · rintro ⟨x, hx, rfl⟩
    rw [mem_span_pair] at hx
    obtain ⟨s, t, h⟩ := hx
    have := congrArg Prod.snd h
    simp at this
    omega
  · rintro ⟨n, rfl⟩
    refine ⟨n • ((2, 9) - (4, 6)), ?_, by simp [mul_comm]⟩
    exact smul_mem _ _ (sub_mem (subset_span (by simp)) (subset_span (by simp)))

/-- The points of the plane with even coordinate sum. -/
def evenPts : Submodule ℤ (ℤ × ℤ) where
  carrier := {v | 2 ∣ v.1 + v.2}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at ha hb ⊢
    omega
  smul_mem' := by
    intro c v hv
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hv ⊢
    rw [← mul_add]
    exact dvd_mul_of_dvd_right hv _

theorem mem_evenPts {v : ℤ × ℤ} : v ∈ evenPts ↔ 2 ∣ v.1 + v.2 := Iff.rfl

theorem evenPts_basis_iff {u v : ℤ × ℤ} (hu : u ∈ evenPts) (hv : v ∈ evenPts) :
    IsBasisOf u v evenPts ↔ det2 u v = 2 ∨ det2 u v = -2 := by
  have coords : ∀ w ∈ evenPts, ∃ α β : ℤ, w.1 = α ∧ w.2 = α + 2 * β := by
    intro w hw
    rw [mem_evenPts] at hw
    exact ⟨w.1, (w.2 - w.1) / 2, rfl, by omega⟩
  obtain ⟨p, q, hp1, hp2⟩ := coords u hu
  obtain ⟨r, s, hr1, hr2⟩ := coords v hv
  have hd : det2 u v = 2 * (p * s - q * r) := by
    unfold det2; rw [hp1, hp2, hr1, hr2]; ring
  constructor
  · intro h
    have h11 : ((1, 1) : ℤ × ℤ) ∈ span ℤ {u, v} := by rw [h.2, mem_evenPts]; decide
    have h02 : ((0, 2) : ℤ × ℤ) ∈ span ℤ {u, v} := by rw [h.2, mem_evenPts]; decide
    rw [mem_span_pair] at h11 h02
    obtain ⟨x, y, hxy⟩ := h11
    obtain ⟨z, w, hzw⟩ := h02
    have e1 := congrArg Prod.fst hxy
    have e2 := congrArg Prod.snd hxy
    have e3 := congrArg Prod.fst hzw
    have e4 := congrArg Prod.snd hzw
    simp at e1 e2 e3 e4
    have : det2 u v * (x * w - y * z) = 2 := by
      have : det2 u v * (x * w - y * z)
          = (x * u.1 + y * v.1) * (z * u.2 + w * v.2)
            - (x * u.2 + y * v.2) * (z * u.1 + w * v.1) := by unfold det2; ring
      rw [this, e1, e2, e3, e4]; ring
    rw [hd, mul_assoc] at this
    have h1 : (p * s - q * r) * (x * w - y * z) = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h2 | h2
    · left; rw [hd, h2]; rfl
    · right; rw [hd, h2]; rfl
  · intro h
    have hD : (p * s - q * r) * (p * s - q * r) = 1 := by
      have : p * s - q * r = 1 ∨ p * s - q * r = -1 := by omega
      rcases this with h | h <;> rw [h] <;> rfl
    refine ⟨indep_of_det (by omega), le_antisymm ?_ ?_⟩
    · rw [span_le]
      rintro x (rfl | rfl)
      · exact hu
      · exact hv
    · intro w hw
      obtain ⟨m, n, hm, hn⟩ := coords w hw
      refine mem_pair ((p * s - q * r) * (m * s - n * r))
        ((p * s - q * r) * (p * n - q * m)) ?_ ?_
      · rw [hp1, hr1, hm]; linear_combination m * hD
      · rw [hp2, hr2, hn]; linear_combination (m + 2 * n) * hD

/-- dev.mod.grid.bases.four-and-six/bases-of-the-even-points: options 0, 1, 4 are bases and
options 2, 3 are not, with the facts of the explanation. -/
theorem bases_of_the_even_points :
    IsBasisOf (1, 1) (0, 2) evenPts ∧ IsBasisOf (1, 1) (1, -1) evenPts ∧
    ¬ IsBasisOf (2, 0) (0, 2) evenPts ∧ ¬ IsBasisOf (1, 1) (2, 2) evenPts ∧
    IsBasisOf (3, 1) (1, 1) evenPts ∧
    (∀ u v : ℤ × ℤ, u ∈ evenPts → v ∈ evenPts →
      (IsBasisOf u v evenPts ↔ det2 u v = 2 ∨ det2 u v = -2)) ∧
    [det2 (1, 1) (0, 2), det2 (1, 1) (1, -1), det2 (2, 0) (0, 2), det2 (1, 1) (2, 2),
      det2 (3, 1) (1, 1)] = [2, -2, 4, 0, 2] := by
  have m : ∀ v : ℤ × ℤ, 2 ∣ v.1 + v.2 → v ∈ evenPts := fun _ h => h
  refine ⟨?_, ?_, ?_, ?_, ?_, fun u v => evenPts_basis_iff, by decide⟩
  all_goals rw [evenPts_basis_iff (m _ (by decide)) (m _ (by decide))]
  all_goals decide

/-- dev.mod.grid.bases.four-and-six/as-many-as-the-whole: for a submodule of `ℤ²` with a basis of
two elements, `aℤ² ⊆ N` for some `a ≥ 1` (the two vectors are a basis of `ℚ²`); `N = ℤ²` does not
follow, and the basis of `N` need not be a basis of `ℤ²`. -/
theorem as_many_as_the_whole :
    (∀ (N : Submodule ℤ (ℤ × ℤ)) (u v : ℤ × ℤ), IsBasisOf u v N →
      (∃ a : ℤ, 1 ≤ a ∧ ∀ x : ℤ × ℤ, a • x ∈ N) ∧
      LinearIndependent ℚ ![((u.1 : ℚ), (u.2 : ℚ)), ((v.1 : ℚ), (v.2 : ℚ))] ∧
      span ℚ {((u.1 : ℚ), (u.2 : ℚ)), ((v.1 : ℚ), (v.2 : ℚ))} = ⊤) ∧
    (∃ N : Submodule ℤ (ℤ × ℤ), IsBasisOf (2, 0) (0, 1) N ∧ N ≠ ⊤ ∧
      ¬ IsBasisOf (2, 0) (0, 1) ⊤) := by
  constructor
  · intro N u v h
    have hd : det2 u v ≠ 0 := by
      intro h0
      have hli := LinearIndependent.pair_iff.1 h.1
      have h1 := hli v.2 (-u.2) (by
        unfold det2 at h0
        ext
        · simp; linear_combination h0
        · simp; ring)
      have hu2 : u.2 = 0 := by simpa using h1.2
      have hv2 : v.2 = 0 := h1.1
      have h2 := hli v.1 (-u.1) (by
        ext
        · simp; ring
        · simp [hu2, hv2])
      have hv1 : v.1 = 0 := h2.1
      have hv : v = 0 := Prod.ext hv1 hv2
      exact h.1.ne_zero 1 (by simpa using hv)
    have huN : u ∈ N := h.2 ▸ subset_span (by simp)
    have hvN : v ∈ N := h.2 ▸ subset_span (by simp)
    constructor
    · have hx : ∀ x : ℤ × ℤ, det2 u v • x ∈ N := by
        intro x
        have e : det2 u v • x
            = (x.1 * v.2 - x.2 * v.1) • u + (u.1 * x.2 - u.2 * x.1) • v := by
          unfold det2
          ext <;> simp <;> ring
        rw [e]
        exact add_mem (N.smul_mem _ huN) (N.smul_mem _ hvN)
      refine ⟨|det2 u v|, Int.one_le_abs hd, fun x => ?_⟩
      rcases abs_choice (det2 u v) with e | e
      · rw [e]; exact hx x
      · rw [e, neg_smul]; exact neg_mem (hx x)
    · have hq : (u.1 : ℚ) * v.2 - u.2 * v.1 ≠ 0 := by
        unfold det2 at hd; exact_mod_cast hd
      constructor
      · rw [LinearIndependent.pair_iff]
        intro s t hst
        have h1 := congrArg Prod.fst hst
        have h2 := congrArg Prod.snd hst
        simp at h1 h2
        have hs : s * ((u.1 : ℚ) * v.2 - u.2 * v.1) = 0 := by
          linear_combination (v.2 : ℚ) * h1 - (v.1 : ℚ) * h2
        have ht : t * ((u.1 : ℚ) * v.2 - u.2 * v.1) = 0 := by
          linear_combination (u.1 : ℚ) * h2 - (u.2 : ℚ) * h1
        exact ⟨(mul_eq_zero.1 hs).resolve_right hq, (mul_eq_zero.1 ht).resolve_right hq⟩
      · rw [eq_top_iff]
        rintro x -
        rw [mem_span_pair]
        refine ⟨(x.1 * v.2 - x.2 * v.1) / ((u.1 : ℚ) * v.2 - u.2 * v.1),
          (u.1 * x.2 - u.2 * x.1) / ((u.1 : ℚ) * v.2 - u.2 * v.1), ?_⟩
        ext
        · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hq]; ring
        · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hq]; ring
  · have hne : ((1, 0) : ℤ × ℤ) ∉ span ℤ {((2, 0) : ℤ × ℤ), (0, 1)} := by
      intro h
      rw [mem_span_pair] at h
      obtain ⟨s, t, h⟩ := h
      have := congrArg Prod.fst h
      simp at this
      omega
    refine ⟨_, ⟨indep_of_det (by decide), rfl⟩, fun h => hne (h ▸ mem_top), fun h => ?_⟩
    exact hne (h.2 ▸ mem_top)

/-! ### Bases of ideals -/

/-- An ideal with a basis is generated by one element. -/
theorem principal_of_free {R : Type*} [CommRing R] [Nontrivial R] (I : Ideal R)
    [Module.Free R I] : ∃ h : R, I = Ideal.span {h} := by
  let B := Module.Free.chooseBasis R I
  have sub : ∀ i j : Module.Free.ChooseBasisIndex R I, i = j := by
    intro i j
    by_contra hij
    have rel : (B j : R) • B i - (B i : R) • B j = 0 := by
      apply Subtype.ext
      simp [mul_comm]
    have := congrArg (fun z => B.repr z j) rel
    simp [hij] at this
    exact B.ne_zero i (Subtype.ext (by simpa using this))
  by_cases hne : Nonempty (Module.Free.ChooseBasisIndex R I)
  · obtain ⟨i⟩ := hne
    refine ⟨(B i : R), le_antisymm (fun x hx => ?_) ?_⟩
    · have hx' : (⟨x, hx⟩ : I) ∈ span R (Set.range B) := by rw [B.span_eq]; trivial
      have hr : Set.range B = {B i} := by
        ext y
        constructor
        · rintro ⟨j, rfl⟩; rw [sub j i]; rfl
        · rintro rfl; exact ⟨i, rfl⟩
      rw [hr, mem_span_singleton] at hx'
      obtain ⟨r, hr⟩ := hx'
      rw [Ideal.mem_span_singleton']
      exact ⟨r, by simpa using congrArg Subtype.val hr⟩
    · rw [Ideal.span_le]
      rintro _ rfl
      exact (B i).2
  · refine ⟨0, ?_⟩
    have : IsEmpty (Module.Free.ChooseBasisIndex R I) := not_nonempty_iff.1 hne
    have : Subsingleton I := B.repr.toEquiv.subsingleton
    rw [Ideal.span_singleton_eq_bot.2 rfl, eq_bot_iff]
    intro x hx
    have := Subsingleton.elim (⟨x, hx⟩ : I) 0
    simpa using congrArg Subtype.val this

/-- The polynomials in two real variables without a constant term. -/
noncomputable def noConst : Ideal (MvPolynomial (Fin 2) ℝ) :=
  RingHom.ker MvPolynomial.constantCoeff

/-- m3: the ideal of all real polynomials in `x, y` without a constant term has no basis. -/
theorem m3 : ¬ Module.Free (MvPolynomial (Fin 2) ℝ) noConst := by
  intro _
  obtain ⟨h, hI⟩ := principal_of_free noConst
  have hX : ∀ i : Fin 2, h ∣ MvPolynomial.X i := by
    intro i
    rw [← Ideal.mem_span_singleton, ← hI]
    simp [noConst, RingHom.mem_ker]
  have hh : MvPolynomial.constantCoeff h = 0 := by
    have : h ∈ noConst := hI ▸ Ideal.mem_span_singleton_self h
    simpa [noConst, RingHom.mem_ker] using this
  have hnu : ¬ IsUnit h := by
    intro hu
    have := hu.map (MvPolynomial.constantCoeff (R := ℝ) (σ := Fin 2))
    rw [hh] at this
    exact not_isUnit_zero this
  have h0 : Associated h (MvPolynomial.X 0) := by
    obtain ⟨k, hk⟩ := hX 0
    rcases (MvPolynomial.prime_X (R := ℝ) (i := (0 : Fin 2))).irreducible.isUnit_or_isUnit hk
      with hu | hu
    · exact absurd hu hnu
    · rw [hk]; exact (associated_mul_unit_right h k hu)
  have : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ∣ MvPolynomial.X 1 :=
    h0.symm.dvd.trans (hX 1)
  rw [MvPolynomial.X_dvd_X] at this
  exact absurd this (by decide)

/-! ### Torsion-free modules -/

/-- m4: over an integral domain a finitely generated module in which `a • x = 0` only for `a = 0`
or `x = 0` is isomorphic to a submodule of some `Rⁿ`. -/
theorem m4 {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (htf : ∀ (a : R) (x : M), a • x = 0 → a = 0 ∨ x = 0) :
    ∃ (n : ℕ) (N : Submodule R (Fin n → R)), Nonempty (M ≃ₗ[R] N) := by
  classical
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn R g
  set F := span R (g '' s) with hF
  have hai : ∀ i : Fin m, ∃ a : R, a ≠ 0 ∧ a • g i ∈ F := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨1, one_ne_zero, by rw [one_smul]; exact subset_span ⟨i, hi, rfl⟩⟩
    · exact hmax i hi
  choose a ha haF using hai
  set p := ∏ i, a i with hp
  have hp0 : p ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => ha i
  have hpF : ∀ x : M, p • x ∈ F := by
    intro x
    have hx : x ∈ span R (Set.range g) := by rw [hg]; trivial
    induction hx using span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [hp, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
      exact F.smul_mem _ (haF i)
    | zero => simp
    | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_comm]; exact F.smul_mem _ hy
  let f : M →ₗ[R] F := LinearMap.codRestrict F (LinearMap.lsmul R M p) hpF
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    have : p • x = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hx)
    exact (htf p x this).resolve_left hp0
  have hr : Set.range (fun i : s => g i) = g '' s := by
    ext y; simp
  let B : Module.Basis s R F :=
    (Module.Basis.span (show LinearIndependent R (fun i : s => g i) from hs)).map
      (LinearEquiv.ofEq _ _ (by rw [hF, hr]))
  let e : F ≃ₗ[R] (Fin (Fintype.card s) → R) := (B.reindex (Fintype.equivFin s)).equivFun
  refine ⟨Fintype.card s, LinearMap.range (e.toLinearMap.comp f), ⟨?_⟩⟩
  exact LinearEquiv.ofInjective _ (e.injective.comp hf)

/-- A finitely generated submodule of `Rⁿ` over a Bezout domain has a basis. -/
theorem free_of_fg_bezout {R : Type*} [CommRing R] [IsDomain R] [IsBezout R] :
    ∀ (n : ℕ) (N : Submodule R (Fin n → R)), N.FG → Module.Free R N := by
  intro n
  induction n with
  | zero =>
    intro N _
    infer_instance
  | succ n ih =>
    intro N hN
    have : Module.Finite R N := Module.Finite.iff_fg.2 hN
    let last : N →ₗ[R] R := (LinearMap.proj (Fin.last n)).comp N.subtype
    let I : Ideal R := LinearMap.range last
    have hI : I.FG := by
      show (LinearMap.range last).FG
      rw [LinearMap.range_eq_map]
      exact Module.Finite.fg_top.map last
    have : I.IsPrincipal := IsBezout.isPrincipal_of_FG I hI
    have hIfree : Module.Free R I := by
      by_cases h0 : Submodule.IsPrincipal.generator I = 0
      · have : I = ⊥ := (Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).2 h0
        rw [this]; infer_instance
      · have hsp : span R {Submodule.IsPrincipal.generator I} = I :=
          Ideal.span_singleton_generator I
        exact Module.Free.of_equiv
          ((LinearEquiv.toSpanNonzeroSingleton R R _ h0).trans (LinearEquiv.ofEq _ _ hsp))
    let f : N →ₗ[R] I := last.rangeRestrict
    have hf : Function.Surjective f := last.surjective_rangeRestrict
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
    have hs' : ∀ y, f (s y) = y := fun y => by
      simpa using LinearMap.congr_fun hs y
    -- the elements with last coordinate zero
    let restr : (Fin (n + 1) → R) →ₗ[R] (Fin n → R) := LinearMap.funLeft R R Fin.castSucc
    let K := LinearMap.ker f
    have hK : K.FG := by
      let q : N →ₗ[R] K := LinearMap.codRestrict K (LinearMap.id - s.comp f) (fun x => by
        show f (x - s (f x)) = 0
        rw [map_sub, hs', sub_self])
      have hq : Function.Surjective q := by
        intro x
        refine ⟨x.1, Subtype.ext ?_⟩
        show x.1 - s (f x.1) = x.1
        rw [LinearMap.mem_ker.1 x.2, map_zero, sub_zero]
      have : Module.Finite R K := Module.Finite.of_surjective q hq
      exact Module.Finite.iff_fg.1 this
    have : Module.Finite R K := Module.Finite.iff_fg.2 hK
    let j : K →ₗ[R] (Fin n → R) := restr.comp (N.subtype.comp K.subtype)
    have hj : Function.Injective j := by
      intro x y hxy
      have h1 : ∀ i : Fin n, x.1.1 i.castSucc = y.1.1 i.castSucc := fun i => congrFun hxy i
      have h2 : ∀ z : K, z.1.1 (Fin.last n) = 0 := fun z =>
        congrArg Subtype.val (LinearMap.mem_ker.1 z.2)
      have : x.1.1 = y.1.1 := by
        funext i
        induction i using Fin.lastCases with
        | last => rw [h2 x, h2 y]
        | cast i => exact h1 i
      exact Subtype.ext (Subtype.ext this)
    have hKfree : Module.Free R K := by
      have : Module.Free R (LinearMap.range j) := by
        apply ih
        rw [LinearMap.range_eq_map]
        exact Module.Finite.fg_top.map j
      exact Module.Free.of_equiv (LinearEquiv.ofInjective j hj).symm
    -- N is the product of the two
    let e : (K × I) →ₗ[R] N := K.subtype.coprod s
    have he : Function.Bijective e := by
      constructor
      · rintro ⟨x, y⟩ ⟨x', y'⟩ h
        have h' : (x : N) + s y = (x' : N) + s y' := h
        have hy : y = y' := by
          have := congrArg f h'
          rwa [map_add, map_add, LinearMap.mem_ker.1 x.2, LinearMap.mem_ker.1 x'.2,
            zero_add, zero_add, hs', hs'] at this
        have hx : x = x' := by
          rw [hy] at h'
          exact Subtype.ext (add_right_cancel h')
        rw [hx, hy]
      · intro z
        have hz : z - s (f z) ∈ K := by
          show f (z - s (f z)) = 0
          rw [map_sub, hs', sub_self]
        refine ⟨(⟨_, hz⟩, f z), ?_⟩
        show z - s (f z) + s (f z) = z
        rw [sub_add_cancel]
    exact Module.Free.of_equiv (LinearEquiv.ofBijective e he)

/-- m5: over an integral domain in which every finitely generated ideal has one generator, every
finitely generated torsion-free module has a basis. -/
theorem m5 {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    (hR : ∀ I : Ideal R, I.FG → ∃ a : R, I = Ideal.span {a})
    [Module.Finite R M] (htf : ∀ (a : R) (x : M), a • x = 0 → a = 0 ∨ x = 0) :
    Module.Free R M := by
  have : IsBezout R := ⟨fun I hI => ⟨hR I hI⟩⟩
  obtain ⟨n, N, ⟨e⟩⟩ := m4 (R := R) htf
  have : Module.Finite R N := Module.Finite.equiv e
  have : Module.Free R N := free_of_fg_bezout n N (Module.Finite.iff_fg.1 this)
  exact Module.Free.of_equiv e.symm

/-! ### Rational numbers -/

/-- Any two rationals are dependent over `ℤ`, so a basis has at most one element. -/
theorem rat_basis_subsingleton {M : Submodule ℤ ℚ} {κ : Type*} (B : Module.Basis κ ℤ M)
    (i j : κ) : i = j := by
  by_contra hij
  set p : ℚ := (B i : ℚ)
  set q : ℚ := (B j : ℚ)
  have hp : p ≠ 0 := fun h => B.ne_zero i (Subtype.ext h)
  have hq : q ≠ 0 := fun h => B.ne_zero j (Subtype.ext h)
  have rel : (q.num * p.den : ℤ) • B i - (p.num * q.den : ℤ) • B j = 0 := by
    apply Subtype.ext
    have h1 : (p.num : ℚ) = p * p.den := (Rat.mul_den_eq_num p).symm
    have h2 : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
    show ((q.num * p.den : ℤ) • p - (p.num * q.den : ℤ) • q : ℚ) = 0
    rw [zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    rw [h1, h2]; ring
  have := congrArg (fun z => B.repr z i) rel
  simp [Ne.symm hij] at this
  exact hq this

/-- m6: the additive group of the rationals has no basis over `ℤ`. -/
theorem m6 : ¬ Module.Free ℤ ℚ := by
  intro _
  let B := Module.Free.chooseBasis ℤ ℚ
  have sub : Subsingleton (Module.Free.ChooseBasisIndex ℤ ℚ) :=
    ⟨rat_basis_subsingleton (B.map Submodule.topEquiv.symm)⟩
  obtain ⟨i⟩ := B.index_nonempty
  have : Unique (Module.Free.ChooseBasisIndex ℤ ℚ) := uniqueOfSubsingleton i
  have h := B.sum_repr (B i / 2)
  rw [Fintype.sum_unique, Subsingleton.elim (default : Module.Free.ChooseBasisIndex ℤ ℚ) i, zsmul_eq_mul] at h
  set n : ℤ := B.repr (B i / 2) i
  have hi : B i ≠ 0 := B.ne_zero i
  have : (2 : ℚ) * n = 1 := by
    have h' : (n : ℚ) * B i = (1 / 2) * B i := by rw [h]; ring
    have := mul_right_cancel₀ hi h'
    rw [this]; norm_num
  have : (2 : ℤ) * n = 1 := by exact_mod_cast this
  omega

/-! ### One equation in three unknowns -/

/-- The integer solutions of `6x + 10y + 15z = 0`. -/
def solutions : Submodule ℤ (ℤ × ℤ × ℤ) :=
  LinearMap.ker ((6 : ℤ) • LinearMap.fst ℤ ℤ (ℤ × ℤ)
    + (10 : ℤ) • (LinearMap.fst ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ))
    + (15 : ℤ) • (LinearMap.snd ℤ ℤ ℤ).comp (LinearMap.snd ℤ ℤ (ℤ × ℤ)))

theorem mem_solutions (v : ℤ × ℤ × ℤ) :
    v ∈ solutions ↔ 6 * v.1 + 10 * v.2.1 + 15 * v.2.2 = 0 := by
  simp [solutions]

/-- m7: `(5,-3,0), (0,3,-2)` are a basis of the solutions of `6x + 10y + 15z = 0`, and with
`(1,1,-1)` a basis of `ℤ³`. -/
theorem m7 :
    (LinearIndependent ℤ ![((5, -3, 0) : ℤ × ℤ × ℤ), (0, 3, -2)] ∧
      span ℤ (Set.range ![((5, -3, 0) : ℤ × ℤ × ℤ), (0, 3, -2)]) = solutions) ∧
    (LinearIndependent ℤ ![((5, -3, 0) : ℤ × ℤ × ℤ), (0, 3, -2), (1, 1, -1)] ∧
      span ℤ (Set.range ![((5, -3, 0) : ℤ × ℤ × ℤ), (0, 3, -2), (1, 1, -1)]) = ⊤) := by
  have h3 : LinearIndependent ℤ ![((5, -3, 0) : ℤ × ℤ × ℤ), (0, 3, -2), (1, 1, -1)] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp [Fin.sum_univ_three, Prod.ext_iff] at hc
    intro i
    fin_cases i <;> simp <;> omega
  refine ⟨⟨?_, ?_⟩, h3, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    simp [Fin.sum_univ_two, Prod.ext_iff] at hc
    intro i
    fin_cases i <;> simp <;> omega
  · apply le_antisymm
    · rw [span_le]
      rintro x ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_solutions]
      fin_cases i <;> simp
    · intro v hv
      rw [mem_solutions] at hv
      rw [mem_span_range_iff_exists_fun]
      refine ⟨![v.1 / 5, -(v.2.2 / 2)], ?_⟩
      simp [Fin.sum_univ_two, Prod.ext_iff]
      omega
  · rw [eq_top_iff]
    rintro v -
    rw [mem_span_range_iff_exists_fun]
    let t := 6 * v.1 + 10 * v.2.1 + 15 * v.2.2
    refine ⟨![(v.1 - t) / 5, -((v.2.2 + t) / 2), t], ?_⟩
    simp [Fin.sum_univ_three, Prod.ext_iff, t]
    omega

/-! ### The three ideals -/

theorem not_free_zmod6 : ¬ Module.Free (ZMod 6) (Ideal.span {(3 : ZMod 6)}) := by
  intro _
  let B := Module.Free.chooseBasis (ZMod 6) (Ideal.span {(3 : ZMod 6)})
  have h3 : (3 : ZMod 6) ∈ Ideal.span {(3 : ZMod 6)} := Ideal.mem_span_singleton_self _
  have kill : ∀ x : Ideal.span {(3 : ZMod 6)}, (2 : ZMod 6) • x = 0 := by
    rintro ⟨x, hx⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    apply Subtype.ext
    show (2 : ZMod 6) * (r * 3) = 0
    have : (6 : ZMod 6) = 0 := by decide
    linear_combination r * this
  rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex (ZMod 6)
    (Ideal.span {(3 : ZMod 6)})) with h | ⟨⟨i⟩⟩
  · have : Subsingleton (Ideal.span {(3 : ZMod 6)}) := B.repr.toEquiv.subsingleton
    have := congrArg Subtype.val
      (Subsingleton.elim (⟨3, h3⟩ : Ideal.span {(3 : ZMod 6)}) 0)
    exact absurd this (show (3 : ZMod 6) ≠ 0 by decide)
  · have := congrArg (fun z => B.repr z i) (kill (B i))
    simp at this
    exact absurd this (show (2 : ZMod 6) ≠ 0 by decide)

theorem two_X_not_principal :
    ¬ ∃ h : ℤ[X], Ideal.span {(2 : ℤ[X]), X} = Ideal.span {h} := by
  rintro ⟨c, hc⟩
  have h2 : c ∣ 2 := by
    rw [← Ideal.mem_span_singleton, ← hc]; exact Ideal.subset_span (by simp)
  have hX : c ∣ X := by
    rw [← Ideal.mem_span_singleton, ← hc]; exact Ideal.subset_span (by simp)
  have hu : IsUnit c := by
    obtain ⟨k, hk⟩ := hX
    rcases (Polynomial.prime_X (R := ℤ)).irreducible.isUnit_or_isUnit hk with hu | hu
    · exact hu
    · have : (X : ℤ[X]) ∣ 2 := by
        have h' : (X : ℤ[X]) ∣ c := by
          rw [hk]; exact (associated_mul_unit_right c k hu).symm.dvd
        exact h'.trans h2
      rw [X_dvd_iff] at this
      norm_num at this
  have h1 : (1 : ℤ[X]) ∈ Ideal.span {(2 : ℤ[X]), X} := by
    rw [hc, Ideal.span_singleton_eq_top.2 hu]; trivial
  rw [Ideal.mem_span_pair] at h1
  obtain ⟨a, b, hab⟩ := h1
  have := congrArg (fun p : ℤ[X] => p.coeff 0) hab
  simp [mul_coeff_zero] at this
  omega

theorem sqrt5_not_principal :
    ¬ ∃ h : ℤ√(-5), Ideal.span {(2 : ℤ√(-5)), ⟨1, 1⟩} = Ideal.span {h} := by
  rintro ⟨c, hc⟩
  have h2 : c ∣ 2 := by
    rw [← Ideal.mem_span_singleton, ← hc]; exact Ideal.subset_span (by simp)
  have h6 : c ∣ ⟨1, 1⟩ := by
    rw [← Ideal.mem_span_singleton, ← hc]; exact Ideal.subset_span (by simp)
  have n4 : c.norm ∣ 4 := by
    obtain ⟨k, hk⟩ := h2
    have : (2 : ℤ√(-5)).norm = 4 := by decide
    exact ⟨k.norm, by rw [← Zsqrtd.norm_mul, ← hk, this]⟩
  have n6 : c.norm ∣ 6 := by
    obtain ⟨k, hk⟩ := h6
    have : (⟨1, 1⟩ : ℤ√(-5)).norm = 6 := by decide
    exact ⟨k.norm, by rw [← Zsqrtd.norm_mul, ← hk, this]⟩
  have n2 : c.norm ∣ 2 := by
    have := Int.dvd_sub n6 n4
    simpa using this
  have hn : c.norm = c.re * c.re + 5 * (c.im * c.im) := by
    rw [Zsqrtd.norm_def]; ring
  have hnn : 0 ≤ c.norm := Zsqrtd.norm_nonneg (by norm_num) c
  have hle : c.norm ≤ 2 := Int.le_of_dvd (by norm_num) n2
  have h1 : c.norm = 1 := by
    have h0 : c.norm ≠ 0 := by
      intro h
      rw [h] at n2
      exact absurd (zero_dvd_iff.1 n2) (by norm_num)
    have h2' : c.norm ≠ 2 := by
      intro h
      rw [hn] at h
      have him : c.im = 0 := by
        by_contra hne
        have : 1 ≤ c.im * c.im := by
          have := mul_self_pos.2 hne
          omega
        nlinarith [mul_self_nonneg c.re]
      rw [him] at h
      have h' : c.re * c.re = 2 := by simpa using h
      have hb1 : -2 ≤ c.re := by nlinarith
      have hb2 : c.re ≤ 2 := by nlinarith
      interval_cases hre : c.re <;> omega
    omega
  have hu : IsUnit c := (Zsqrtd.norm_eq_one_iff' (by norm_num) c).1 h1
  have h1m : (1 : ℤ√(-5)) ∈ Ideal.span {(2 : ℤ√(-5)), ⟨1, 1⟩} := by
    rw [hc, Ideal.span_singleton_eq_top.2 hu]; trivial
  rw [Ideal.mem_span_pair] at h1m
  obtain ⟨a, b, hab⟩ := h1m
  have hr := congrArg Zsqrtd.re hab
  have hi := congrArg Zsqrtd.im hab
  simp [Zsqrtd.re_mul, Zsqrtd.im_mul] at hr hi
  omega

/-- m8: `{0,3}` in `ℤ/6`, `(2, X)` in `ℤ[X]` and `(2, 1+√-5)` in `ℤ[√-5]` have no basis. -/
theorem m8 :
    ((Ideal.span {(3 : ZMod 6)} : Set (ZMod 6)) = {0, 3}) ∧
    ¬ Module.Free (ZMod 6) (Ideal.span {(3 : ZMod 6)}) ∧
    ¬ Module.Free ℤ[X] (Ideal.span {(2 : ℤ[X]), X}) ∧
    ¬ Module.Free (ℤ√(-5)) (Ideal.span {(2 : ℤ√(-5)), ⟨1, 1⟩}) := by
  refine ⟨?_, not_free_zmod6, fun _ => two_X_not_principal (principal_of_free _),
    fun _ => ?_⟩
  · ext x
    rw [SetLike.mem_coe, Ideal.mem_span_singleton', Set.mem_insert_iff,
      Set.mem_singleton_iff]
    revert x
    decide
  · have : Nontrivial (ℤ√(-5)) := ⟨⟨0, 1, by decide⟩⟩
    exact sqrt5_not_principal (principal_of_free _)

/-! ### Groups of fractions -/

/-- m9: a subgroup `M` of `ℚ` has a basis over `ℤ` iff some integer `a ≥ 1` makes `a x` an
integer for all `x` in `M`; the group generated by all `1/p`, `p` prime, has no basis. -/
theorem m9 :
    (∀ M : Submodule ℤ ℚ, Module.Free ℤ M ↔
      ∃ a : ℤ, 1 ≤ a ∧ ∀ x ∈ M, ∃ n : ℤ, (a : ℚ) * x = n) ∧
    ¬ Module.Free ℤ (span ℤ {x : ℚ | ∃ p : ℕ, p.Prime ∧ x = 1 / p}) := by
  have main : ∀ M : Submodule ℤ ℚ, Module.Free ℤ M ↔
      ∃ a : ℤ, 1 ≤ a ∧ ∀ x ∈ M, ∃ n : ℤ, (a : ℚ) * x = n := by
    intro M
    constructor
    · intro _
      let B := Module.Free.chooseBasis ℤ M
      rcases isEmpty_or_nonempty (Module.Free.ChooseBasisIndex ℤ M) with h | ⟨⟨i⟩⟩
      · have : Subsingleton M := B.repr.toEquiv.subsingleton
        refine ⟨1, le_rfl, fun x hx => ⟨0, ?_⟩⟩
        have := congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : M) 0)
        simp at this
        simp [this]
      · have : Unique (Module.Free.ChooseBasisIndex ℤ M) :=
          { default := i, uniq := fun j => rat_basis_subsingleton B j i }
        set q : ℚ := (B i : ℚ) with hq
        refine ⟨(q.den : ℤ), by exact_mod_cast q.den_pos, fun x hx => ?_⟩
        have h := congrArg Subtype.val (B.sum_repr ⟨x, hx⟩)
        rw [Fintype.sum_unique] at h
        have h' : (B.repr ⟨x, hx⟩ i : ℚ) * q = x := by
          have e : (default : Module.Free.ChooseBasisIndex ℤ M) = i := Subsingleton.elim _ _
          rw [e] at h
          simpa [zsmul_eq_mul] using h
        generalize B.repr ⟨x, hx⟩ i = k at h'
        refine ⟨k * q.num, ?_⟩
        rw [← h']
        push_cast
        rw [← Rat.mul_den_eq_num q]
        ring
    · rintro ⟨a, ha, h⟩
      let L : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap
      have hL : Function.Injective L := fun x y hxy => by
        have : (x : ℚ) = y := hxy
        exact_mod_cast this
      let f : M →ₗ[ℤ] ℚ := a • M.subtype
      have hf : Function.Injective f := by
        intro x y hxy
        have : (a : ℚ) * x.1 = a * y.1 := by
          simpa [f, zsmul_eq_mul] using hxy
        have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
        exact Subtype.ext (mul_left_cancel₀ ha' this)
      have hmem : ∀ x : M, f x ∈ LinearMap.range L := by
        intro x
        obtain ⟨n, hn⟩ := h x.1 x.2
        refine ⟨n, ?_⟩
        show (n : ℚ) = a • (x : ℚ)
        rw [zsmul_eq_mul, hn]
      let g : M →ₗ[ℤ] ℤ :=
        (LinearEquiv.ofInjective L hL).symm.toLinearMap.comp
          (LinearMap.codRestrict (LinearMap.range L) f hmem)
      have hg : Function.Injective g := by
        refine (LinearEquiv.ofInjective L hL).symm.injective.comp ?_
        intro x y hxy
        exact hf (congrArg Subtype.val hxy)
      exact Module.Free.of_equiv (LinearEquiv.ofInjective g hg).symm
  refine ⟨main, fun hfree => ?_⟩
  obtain ⟨a, ha, h⟩ := (main _).1 hfree
  obtain ⟨p, hp, hpr⟩ := Nat.exists_infinite_primes (a.toNat + 1)
  obtain ⟨n, hn⟩ := h (1 / p) (subset_span ⟨p, hpr, rfl⟩)
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpr.ne_zero
  have : (a : ℚ) = n * p := by
    rw [← hn]; field_simp
  have : a = n * p := by exact_mod_cast this
  have hdvd : (p : ℤ) ∣ a := ⟨n, by rw [this]; ring⟩
  have := Int.le_of_dvd (by omega) hdvd
  omega

/-! ### Drills on ideals -/

/-- dev.mod.grid.bases.four-and-six/rings-with-bases: every ideal of `ℤ`, `ℚ[X]`, `ℝ` has a
basis, not so for `ℤ/6` and `ℤ[X]`; with the facts of the explanation and of the notes. -/
theorem rings_with_bases :
    (∀ I : Ideal ℤ, Module.Free ℤ I) ∧
    ¬ (∀ I : Ideal (ZMod 6), Module.Free (ZMod 6) I) ∧
    (∀ I : Ideal ℚ[X], Module.Free ℚ[X] I) ∧
    ¬ (∀ I : Ideal ℤ[X], Module.Free ℤ[X] I) ∧
    (∀ I : Ideal ℝ, Module.Free ℝ I) ∧
    (IsPrincipalIdealRing ℤ ∧ IsDomain ℤ) ∧
    (∀ (k : Type) [Field k], IsPrincipalIdealRing k[X] ∧ IsDomain k[X]) ∧
    (∀ (k : Type) [Field k], IsPrincipalIdealRing k ∧ IsDomain k) ∧
    (∀ I : Ideal (ZMod 6), ∃ a, I = Ideal.span {a}) ∧
    (2 : ZMod 6) * 3 = 0 ∧
    (¬ ∃ h : ℤ[X], Ideal.span {(2 : ℤ[X]), X} = Ideal.span {h}) ∧
    ((Ideal.span {(3 : ZMod 6)} : Set (ZMod 6)) = {0, 3}) ∧
    ¬ Module.Free (ZMod 6) (Ideal.span {(3 : ZMod 6)}) := by
  refine ⟨fun I => inferInstance, fun h => not_free_zmod6 (h _), fun I => inferInstance,
    fun h => two_X_not_principal ?_, fun I => inferInstance, ⟨inferInstance, inferInstance⟩,
    fun k _ => ⟨inferInstance, inferInstance⟩, fun k _ => ⟨inferInstance, inferInstance⟩,
    fun I => ?_, by decide, two_X_not_principal, m8.1, not_free_zmod6⟩
  · have := h (Ideal.span {(2 : ℤ[X]), X})
    exact principal_of_free _
  · have : IsPrincipalIdealRing (ZMod 6) :=
      IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod 6))
        ZMod.intCast_surjective
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
    exact ⟨a, ha⟩

/-- dev.mod.grid.bases.four-and-six/two-and-x: lines 1 to 3 are true (the elements of `I` are the
`2f + Xg`, so `2, X` generate `I`, and neither is a multiple of the other), but `2, X` are not
independent although neither is a multiple of the other, so line 4 is the first that does not
follow; and `2, X` is no basis of `I`. -/
theorem two_and_x :
    (∀ z : ℤ[X], z ∈ Ideal.span {(2 : ℤ[X]), X} ↔ ∃ f g : ℤ[X], z = 2 * f + X * g) ∧
    (¬ (2 : ℤ[X]) ∣ X) ∧ (¬ (X : ℤ[X]) ∣ 2) ∧
    (X * 2 - 2 * X = (0 : ℤ[X]) ∧ (X : ℤ[X]) ≠ 0 ∧ (2 : ℤ[X]) ≠ 0) ∧
    ¬ LinearIndependent ℤ[X] ![(2 : ℤ[X]), X] := by
  refine ⟨fun z => ?_, ?_, ?_, ⟨by ring, X_ne_zero, two_ne_zero⟩, ?_⟩
  · rw [Ideal.mem_span_pair]
    constructor
    · rintro ⟨a, b, h⟩; exact ⟨a, b, by rw [← h]; ring⟩
    · rintro ⟨a, b, h⟩; exact ⟨a, b, by rw [h]; ring⟩
  · rintro ⟨k, hk⟩
    have := congrArg (fun p : ℤ[X] => p.coeff 1) hk
    simp [coeff_ofNat_mul] at this
    omega
  · intro h
    rw [X_dvd_iff] at h
    norm_num at h
  · intro h
    have := (LinearIndependent.pair_iff.1 h X (-2) (by simp [mul_comm])).1
    exact X_ne_zero this

/-- dev.mod.grid.bases.four-and-six/find-the-relation: `k = 5`, `l = 2` is the smallest relation
`6k = 15l` with `k ≥ 1`, and `3` is the only positive basis of `6ℤ + 15ℤ`. -/
theorem find_the_relation :
    (IsLeast {k : ℤ | 1 ≤ k ∧ ∃ l : ℤ, k * 6 = l * 15} 5) ∧
    (∀ l : ℤ, (5 : ℤ) * 6 = l * 15 ↔ l = 2) ∧
    (Ideal.span {(6 : ℤ), 15} = Ideal.span {3}) ∧
    ((3 : ℤ) = 15 - 2 * 6) ∧
    (∀ b : ℤ, (0 < b ∧ ∃ B : Module.Basis (Fin 1) ℤ (Ideal.span {(6 : ℤ), 15}),
      (B 0 : ℤ) = b) ↔ b = 3) := by
  have hI : Ideal.span {(6 : ℤ), 15} = Ideal.span {3} := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · exact Ideal.mem_span_singleton.2 (by norm_num)
      · exact Ideal.mem_span_singleton.2 (by norm_num)
    · rw [Ideal.span_le]
      rintro x rfl
      exact Ideal.mem_span_pair.2 ⟨-2, 1, by norm_num⟩
  refine ⟨⟨⟨by norm_num, 2, by norm_num⟩, ?_⟩, fun l => by omega, hI, by norm_num,
    fun b => ⟨?_, ?_⟩⟩
  · rintro k ⟨hk, l, h⟩
    omega
  · rintro ⟨hb, B, hB⟩
    have hbI : b ∈ Ideal.span {(6 : ℤ), 15} := hB ▸ (B 0).2
    have h3b : (3 : ℤ) ∣ b := Ideal.mem_span_singleton.1 (hI ▸ hbI)
    have h3I : (3 : ℤ) ∈ Ideal.span {(6 : ℤ), 15} := by
      rw [hI]; exact Ideal.mem_span_singleton_self _
    have h := congrArg Subtype.val (B.sum_repr ⟨3, h3I⟩)
    rw [Fin.sum_univ_one] at h
    have hb3 : b ∣ 3 := by
      refine ⟨B.repr ⟨3, h3I⟩ 0, ?_⟩
      rw [← hB, mul_comm]
      simpa using h.symm
    exact Int.dvd_antisymm (by omega) (by norm_num) hb3 h3b
  · intro hb
    subst hb
    refine ⟨by norm_num, ?_⟩
    have h3 : (3 : ℤ) ≠ 0 := by norm_num
    let e : ℤ ≃ₗ[ℤ] Ideal.span {(6 : ℤ), 15} :=
      (LinearEquiv.toSpanNonzeroSingleton ℤ ℤ 3 h3).trans (LinearEquiv.ofEq _ _ hI.symm)
    refine ⟨(Module.Basis.singleton (Fin 1) ℤ).map e, ?_⟩
    rw [Module.Basis.map_apply, Module.Basis.singleton_apply]
    show (1 : ℤ) • (3 : ℤ) = 3
    simp

end Arche.Lessons.Claims.PidB3
