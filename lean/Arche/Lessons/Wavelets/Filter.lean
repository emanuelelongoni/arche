import Arche.Lessons.HilbertSpaces.Orthonormal

/-! Two filters split a sequence: `ana.wavelets.filter`. -/

noncomputable section
open Submodule
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace Arche.Lessons.Wavelets.Filter

/-- The square summable sequences on `ℤ`. -/
abbrev Seq := lp (fun _ : ℤ => ℂ) 2

lemma summable_sq (a : Seq) : Summable fun n => ‖a n‖^2 := by
  simpa using (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)

lemma mem_of_sq {a : ℤ → ℂ} (h : Summable fun n => ‖a n‖^2) : Memℓp a 2 :=
  (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr (by simpa using h)

/-- The translate `(a_{n-2k})_n`. -/
def shift (k : ℤ) (a : ℤ → ℂ) : ℤ → ℂ := fun n => a (n - 2*k)

/-- The partner `g_n = (-1)^n \bar h_{1-n}`. -/
def partner (h : ℤ → ℂ) : ℤ → ℂ := fun n => (-1)^n * conj (h (1 - n))

lemma norm_partner (h : ℤ → ℂ) (n : ℤ) : ‖partner h n‖ = ‖h (1-n)‖ := by
  simp [partner]

lemma sq_shift {a : ℤ → ℂ} (h : Summable fun n => ‖a n‖^2) (k : ℤ) :
    Summable fun n => ‖shift k a n‖^2 :=
  h.comp_injective (i := fun n : ℤ => n - 2*k) (sub_left_injective)

lemma sq_partner {h : ℤ → ℂ} (hs : Summable fun n => ‖h n‖^2) :
    Summable fun n => ‖partner h n‖^2 := by
  simp only [norm_partner]
  exact hs.comp_injective (i := fun n : ℤ => 1 - n) sub_right_injective

/-- The class of a sequence in `ℓ²(ℤ)`. -/
def seq (a : ℤ → ℂ) : Seq := open Classical in if h : Memℓp a 2 then ⟨a, h⟩ else 0

lemma seq_apply {a : ℤ → ℂ} (h : Summable fun n => ‖a n‖^2) (n : ℤ) : seq a n = a n := by
  simp [seq, mem_of_sq h]

lemma seq_inner {a b : ℤ → ℂ} (ha : Summable fun n => ‖a n‖^2)
    (hb : Summable fun n => ‖b n‖^2) : ⟪seq a, seq b⟫_ℂ = ∑' n, b n * conj (a n) := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun n => by rw [seq_apply ha, seq_apply hb]; simp

/-- The two families `(h_{n-2k})_n` and `(g_{n-2k})_n`. -/
def family (h : ℤ → ℂ) : ℤ ⊕ ℤ → Seq :=
  Sum.elim (fun k => seq (shift k h)) (fun k => seq (shift k (partner h)))

variable {h : ℤ → ℂ}

/-- Translation of the summation index by an even number. -/
lemma translate (a b : ℤ → ℂ) (k l : ℤ) :
    ∑' n, shift l b n * conj (shift k a n) = ∑' n, b n * conj (a (n - 2*(k-l))) := by
  rw [← (Equiv.addRight (2*l)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [shift, Equiv.coe_addRight]
  congr 3 <;> ring_nf

lemma sign (n k : ℤ) : (-1:ℂ)^(n - 2*k) = (-1)^n := by
  rw [zpow_sub₀ (by norm_num), zpow_mul]; norm_num

/-- Step 1, the products of the partner sequences. -/
lemma partners (ho : ∀ k : ℤ, ∑' n, h n * conj (h (n - 2*k)) = if k = 0 then 1 else 0) (k : ℤ) :
    ∑' n, partner h n * conj (partner h (n - 2*k)) = if k = 0 then 1 else 0 := by
  have e : ∑' n, partner h n * conj (partner h (n - 2*k)) = ∑' m, conj (h m) * h (m + 2*k) := by
    rw [← (Equiv.subLeft (1:ℤ)).tsum_eq (fun m => conj (h m) * h (m + 2*k))]
    refine tsum_congr fun n => ?_
    simp only [partner, Equiv.subLeft_apply, map_mul, Complex.conj_conj, map_zpow₀, map_neg, map_one]
    rw [sign, mul_mul_mul_comm, ← mul_zpow]
    norm_num
    left; congr 1; ring
  have c := congrArg conj (ho (-k))
  rw [Complex.conj_tsum] at c
  rw [e]
  refine Eq.trans (tsum_congr fun m => ?_) (c.trans ?_)
  · simp only [map_mul, Complex.conj_conj]; congr 2; ring
  · by_cases hk : k = 0 <;> simp [hk]

/-- Step 1, the mixed products: the substitution `n ↦ 1-n+2k` changes the sign. -/
lemma mixed (h : ℤ → ℂ) (k : ℤ) : ∑' n, h n * conj (partner h (n - 2*k)) = 0 := by
  have e : ∀ n, h n * conj (partner h (n - 2*k)) = h n * ((-1)^n * h (1 - n + 2*k)) := by
    intro n
    simp only [partner, map_mul, Complex.conj_conj, map_zpow₀, map_neg, map_one]
    rw [sign]; congr 3; ring
  simp only [e]
  have c : ∑' n, h n * ((-1)^n * h (1 - n + 2*k)) = - ∑' n, h n * ((-1)^n * h (1 - n + 2*k)) := by
    rw [← tsum_neg]
    rw [← (Equiv.subLeft (1+2*k)).tsum_eq (fun n => h n * ((-1:ℂ)^n * h (1 - n + 2*k)))]
    refine tsum_congr fun n => ?_
    simp only [Equiv.subLeft_apply]
    have s : (-1:ℂ)^(1+2*k-n) = - (-1)^n := by
      rw [zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_mul]
      rcases Int.even_or_odd n with hn | hn
      · simp [hn.neg_one_zpow]
      · simp [hn.neg_one_zpow]
    rw [s, show 1 - (1+2*k-n) + 2*k = n by ring, show 1+2*k-n = 1-n+2*k by ring]
    ring
  exact self_eq_neg.mp c

/-- Step 1: the two families together are orthonormal. -/
lemma orthonormal (hs : Summable fun n => ‖h n‖^2)
    (ho : ∀ k : ℤ, ∑' n, h n * conj (h (n - 2*k)) = if k = 0 then 1 else 0) :
    Orthonormal ℂ (family h) := by
  classical
  have gs := sq_partner hs
  have hg (k l : ℤ) : ⟪seq (shift k (partner h)), seq (shift l h)⟫_ℂ = 0 := by
    rw [seq_inner (sq_shift gs k) (sq_shift hs l), translate, mixed]
  rw [orthonormal_iff_ite]
  rintro (k | k) (l | l)
  · simp only [family, Sum.elim_inl]
    rw [seq_inner (sq_shift hs k) (sq_shift hs l), translate, ho]
    simp [sub_eq_zero]
  · simp only [family, Sum.elim_inl, Sum.elim_inr]
    rw [← inner_conj_symm, hg]; simp
  · simp only [family, Sum.elim_inl, Sum.elim_inr]
    rw [hg]; simp
  · simp only [family, Sum.elim_inr]
    rw [seq_inner (sq_shift gs k) (sq_shift gs l), translate, partners ho]
    simp [sub_eq_zero]

/-- The indices `m-2k` and `1-m+2k` run through all integers. -/
def parity (m : ℤ) : ℤ ⊕ ℤ ≃ ℤ := by
  refine Equiv.ofBijective (Sum.elim (fun k => m - 2*k) (fun k => 1 - (m - 2*k))) ⟨?_, ?_⟩
  · rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
    · congr 1; omega
    · omega
    · omega
    · congr 1; omega
  · intro n
    rcases Int.even_or_odd' (m - n) with ⟨k, hk | hk⟩
    · exact ⟨.inl k, by simp only [Sum.elim_inl]; omega⟩
    · exact ⟨.inr (m - k - 1), by simp only [Sum.elim_inr]; omega⟩

/-- `ana.wavelets.filter.proof`. The sequences `(h_{n-2k})_n` and `(g_{n-2k})_n` together are an
orthonormal basis of `ℓ²(ℤ)`. -/
theorem certificate (hs : Summable fun n => ‖h n‖^2)
    (ho : ∀ k : ℤ, ∑' n, h n * conj (h (n - 2*k)) = if k = 0 then 1 else 0) :
    (∀ i n, family h i n = Sum.elim (fun k => h (n - 2*k))
      (fun k => (-1)^(n - 2*k) * conj (h (1 - (n - 2*k)))) i) ∧
    Orthonormal ℂ (family h) ∧
    (span ℂ (Set.range (family h))).topologicalClosure = ⊤ := by
  classical
  have gs := sq_partner hs
  have val : ∀ i n, family h i n = Sum.elim (fun k => h (n - 2*k))
      (fun k => (-1)^(n - 2*k) * conj (h (1 - (n - 2*k)))) i := by
    rintro (k | k) n
    · exact seq_apply (sq_shift hs k) n
    · exact seq_apply (sq_shift gs k) n
  have o := orthonormal hs ho
  refine ⟨val, o, ?_⟩
  set M := (span ℂ (Set.range (family h))).topologicalClosure with hM
  -- the sum of all `|h_n|²` is one
  have one : ∑' n, ‖h n‖^2 = 1 := by
    have t := ho 0
    simp only [mul_zero, sub_zero, ite_true] at t
    have e : ∀ n, h n * conj (h n) = ((‖h n‖^2 : ℝ) : ℂ) := fun n => by simp [RCLike.mul_conj]
    simp only [e] at t
    rw [← Complex.ofReal_tsum] at t
    exact_mod_cast t
  -- Step 2: each unit vector lies in the closed span
  have unit (m : ℤ) : lp.single 2 m (1:ℂ) ∈ M := by
    have sq : ∑' i, ‖⟪family h i, lp.single 2 m (1:ℂ)⟫_ℂ‖^2 = 1 := by
      rw [← one, ← (parity m).tsum_eq]
      refine tsum_congr fun i => ?_
      rw [lp.inner_single_right, val]
      rcases i with k | k
      · simp [show parity m (.inl k) = m - 2*k from rfl]
      · simp [show parity m (.inr k) = 1 - (m - 2*k) from rfl]
    have p := (HilbertSpaces.Orthonormal.projection o (lp.single 2 m (1:ℂ))).2.2.2
    rw [sq, lp.norm_single (by norm_num)] at p
    have z : ‖lp.single 2 m (1:ℂ) - M.starProjection (lp.single 2 m (1:ℂ))‖^2 = 0 := by
      simp only [norm_one] at p; linarith
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at z
    exact M.starProjection_eq_self_iff.mp z.symm
  -- the unit vectors span a dense subspace
  refine top_unique fun a _ => ?_
  refine (isClosed_topologicalClosure _).mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) a) (Filter.Eventually.of_forall fun s => ?_)
  refine M.sum_mem fun m _ => ?_
  have e : lp.single 2 m (a m) = a m • lp.single (E := fun _ : ℤ => ℂ) 2 m (1:ℂ) := by
    rw [← lp.single_smul]; simp
  rw [e]; exact M.smul_mem _ (unit m)

end Arche.Lessons.Wavelets.Filter
