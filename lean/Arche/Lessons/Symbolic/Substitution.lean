import Mathlib.Data.Matrix.Mul
import Arche.Lessons.Positive.Perron
import Arche.Lessons.Symbolic.Words

namespace Arche.Lessons.Symbolic.Substitution

open Arche.Lessons.Symbolic.Words Filter Topology Matrix

/-! ### Step 1: a fixed sequence -/

section Words
/-! ### Step 1: a fixed sequence -/

variable {A : Type*} {ζ : A → List A}

/-- Step 1: the lengths of the words `ζ^{jm}(a)` tend to infinity, because each `ζ^k(b)` has at
least the length `2`. -/
lemma long [Nontrivial A] (hζ : ∀ b, ζ b ≠ []) {k : ℕ} (hk : ∀ a b, a ∈ pow ζ k b) {j : ℕ}
    (hj : 1 ≤ j) (a : A) (n : ℕ) : n < (pow ζ (j * (k * n)) a).length := by
  have two (b : A) : 2 ≤ (pow ζ k b).length := by
    obtain ⟨c, d, ne⟩ := exists_pair_ne A
    have hc := hk c b
    have hd := hk d b
    by_contra! lt
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp
      (show (pow ζ k b).length = 1 by have := List.length_pos_of_mem hc; omega)
    rw [he, List.mem_singleton] at hc hd
    exact ne (hc.trans hd.symm)
  have double (w : List A) : 2 * w.length ≤ (w.flatMap (pow ζ k)).length := by
    induction w with
    | nil => simp
    | cons b w ih =>
      have := two b
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      omega
  have base (n : ℕ) : n < (pow ζ (k * n) a).length := by
    induction n with
    | zero => simp [pow]
    | succ n ih =>
      rw [show k * (n + 1) = k + k * n by ring, pow_add]
      have := double (pow ζ (k * n) a)
      omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show (1 + t) * (k * n) = t * (k * n) + k * n by ring, pow_add]
  exact (base n).trans_le (length_flatMap_ge (pow_ne hζ _) _)

/-- Part (a). -/
lemma exists_fixed [Finite A] [Nontrivial A] (hζ : ∀ b, ζ b ≠ []) (hp : Primitive ζ) :
    ∃ j ≥ 1, ∃ x : ℕ → A, (image ζ)^[j] x = x := by
  obtain ⟨k, hk1, hk⟩ := hp
  -- the first letters
  let f : A → A := fun a => (ζ a).head (hζ a)
  have first (n : ℕ) (b : A) : [f^[n] b] <+: pow ζ n b := by
    induction n with
    | zero => exact List.prefix_rfl
    | succ n ih =>
      obtain ⟨r, hr⟩ := ih
      rw [pow, Function.iterate_succ_apply', Function.iterate_succ_apply', ← pow, ← hr, act_append]
      refine List.IsPrefix.trans ?_ (List.prefix_append _ _)
      refine ⟨(ζ (f^[n] b)).tail, ?_⟩
      simp only [act, List.flatMap_singleton, f, List.singleton_append]
      exact List.cons_head_tail _
  obtain ⟨a, j, hj, ha⟩ : ∃ a, ∃ j ≥ 1, f^[j] a = a := by
    obtain ⟨b⟩ := (inferInstance : Nonempty A)
    obtain ⟨i, i', ne, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => f^[i] b)
    wlog lt : i < i' generalizing i i'
    · exact this i' i ne.symm h.symm (by omega)
    refine ⟨f^[i] b, i' - i, by omega, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le]
    exact h.symm
  -- `ζ^{j(m+1)}(a)` begins with `ζ^{jm}(a)`
  have ext (m : ℕ) : pow ζ (j * m) a <+: pow ζ (j * (m + 1)) a := by
    obtain ⟨r, hr⟩ := first j a
    rw [ha] at hr
    rw [mul_add, mul_one, pow_add, ← hr, List.flatMap_append, List.flatMap_singleton]
    exact List.prefix_append _ _
  have grow (n : ℕ) : n < (pow ζ (j * (k * n)) a).length := long hζ hk hj a n
  have mono {m n : ℕ} (h : m ≤ n) : pow ζ (j * m) a <+: pow ζ (j * n) a := by
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => exact ih.trans (ext n)
  -- the sequence that begins with all these words
  let x : ℕ → A := fun n => (pow ζ (j * (k * (n + 1))) a).getD n a
  have hx (n : ℕ) : word x 0 (pow ζ (j * (k * n)) a).length = pow ζ (j * (k * n)) a :=
    prefix_limit (W := fun n => pow ζ (j * (k * n)) a)
      (fun n => mono (Nat.mul_le_mul_left k n.le_succ))
      (fun n => (Nat.lt_succ_self n).trans (grow (n + 1))) a n
  have step (n : ℕ) : (act ζ)^[j] (pow ζ (j * (k * n)) a) = pow ζ (j * (k * n + 1)) a := by
    rw [pow, ← Function.iterate_add_apply, pow, mul_add, mul_one, add_comm]
  have hx' (n : ℕ) : word x 0 (pow ζ (j * (k * n + 1)) a).length = pow ζ (j * (k * n + 1)) a := by
    have h : pow ζ (j * (k * n + 1)) a <+: pow ζ (j * (k * (n + 1))) a :=
      mono (by rw [mul_add]; omega)
    have p := word_prefix x h.length_le
    rw [hx (n + 1)] at p
    exact (List.prefix_of_prefix_length_le p h (by simp)).eq_of_length (by simp)
  refine ⟨j, hj, x, eq_of_words fun n => ⟨(pow ζ (j * (k * n + 1)) a).length, ?_, ?_⟩⟩
  · exact (grow n).trans_le (ext _).length_le
  · have := iter_image_spec hζ x j (pow ζ (j * (k * n)) a).length
    rw [hx, step] at this
    rw [this, hx']

end Words

/-! ### Steps 2 and 3: the eigenvector -/

section Eigenvector
variable {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]

/-- Step 2: a positive eigenvector of `M`, from one of `M^k`. -/
lemma exists_eigen (M : Matrix A A ℝ) (hM : ∀ a b, 0 ≤ M a b) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : ∀ a b, 0 < (M ^ k) a b) :
    ∃ (v : A → ℝ) (r : ℝ), (∀ a, 0 < v a) ∧ ∑ a, v a = 1 ∧ 0 < r ∧ M *ᵥ v = r • v := by
  obtain ⟨μ, hμ, u, hu, e⟩ := Positive.Perron.bestRatio (M ^ k) hk
  let r := μ ^ ((k : ℝ)⁻¹)
  have hr : 0 < r := Real.rpow_pos_of_pos hμ _
  have rk : r ^ k = μ := Real.rpow_inv_natCast_pow hμ.le (by omega)
  let g : ℕ → A → ℝ := fun i => (r⁻¹) ^ i • (M ^ i *ᵥ u)
  have gk : g k = g 0 := by
    simp only [g, e, smul_smul, inv_pow, rk, inv_mul_cancel₀ hμ.ne', pow_zero, one_smul,
      one_mulVec, inv_one]
  let z := ∑ i ∈ Finset.range k, g i
  have hz : M *ᵥ z = r • z := by
    have st (i : ℕ) : M *ᵥ g i = r • g (i + 1) := by
      simp only [g, mulVec_smul, smul_smul, mulVec_mulVec, ← pow_succ']
      congr 1
      rw [pow_succ]
      field_simp
    have sh : ∑ i ∈ Finset.range k, g (i + 1) = z := by
      have a := Finset.sum_range_succ g k
      rw [Finset.sum_range_succ' g k, gk] at a
      exact add_right_cancel a
    rw [mulVec_sum, Finset.sum_congr rfl fun i _ => st i, ← Finset.smul_sum, sh]
  have pow_nn (i : ℕ) : ∀ a b, 0 ≤ (M ^ i) a b := by
    induction i with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
    | succ i ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ => mul_nonneg (ih a c) (hM c b)
  have pos (a : A) : 0 < z a := by
    simp only [z, Finset.sum_apply]
    refine Finset.sum_pos' (fun i _ => ?_) ⟨0, Finset.mem_range.mpr hk1, by simpa [g] using hu a⟩
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ => mul_nonneg (pow_nn i a c) (hu c).le)
  have sp : 0 < ∑ a, z a := Finset.sum_pos (fun a _ => pos a) Finset.univ_nonempty
  refine ⟨(∑ a, z a)⁻¹ • z, r, fun a => mul_pos (inv_pos.mpr sp) (pos a), ?_, hr, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ sp.ne'
  · rw [mulVec_smul, hz, smul_comm]

/-- The largest `s` with `y ≥ s v`. -/
noncomputable def lo (v y : A → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty fun a => y a / v a
/-- The smallest `S` with `y ≤ S v`. -/
noncomputable def hi (v y : A → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a => y a / v a

section Contraction
variable {v : A → ℝ} (hv : ∀ a, 0 < v a)
include hv

omit [DecidableEq A] in
lemma le_lo {y : A → ℝ} {s : ℝ} : s ≤ lo v y ↔ ∀ a, s * v a ≤ y a := by
  simp [lo, Finset.le_inf'_iff, le_div_iff₀ (hv _)]

omit [DecidableEq A] in
lemma hi_le {y : A → ℝ} {s : ℝ} : hi v y ≤ s ↔ ∀ a, y a ≤ s * v a := by
  simp [hi, Finset.sup'_le_iff, div_le_iff₀ (hv _)]

omit [DecidableEq A] in
/-- A nonnegative matrix with `Nv = v` keeps the bounds `s` and `S`. -/
lemma keep {N : Matrix A A ℝ} (hN : ∀ a b, 0 ≤ N a b) (e : N *ᵥ v = v) (y : A → ℝ) :
    lo v y ≤ lo v (N *ᵥ y) ∧ hi v (N *ᵥ y) ≤ hi v y := by
  have sc (s : ℝ) (a : A) : s * v a = ∑ c, N a c * (s * v c) := by
    conv_lhs => rw [← e]
    simp only [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  constructor
  · rw [le_lo hv]
    intro a
    rw [sc]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ((le_lo hv).mp le_rfl c) (hN a c)
  · rw [hi_le hv]
    intro a
    rw [sc]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ((hi_le hv).mp le_rfl c) (hN a c)

omit [DecidableEq A] in
/-- Step 3: `S(Py) - s(Py) ≤ (1 - δ/2)(S(y) - s(y))`. -/
lemma contract (sum : ∑ a, v a = 1) {P : Matrix A A ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hP : ∀ a c, δ * v a ≤ P a c) (e : P *ᵥ v = v) (y : A → ℝ) :
    hi v (P *ᵥ y) - lo v (P *ᵥ y) ≤ (1 - δ / 2) * (hi v y - lo v y) := by
  have nn (a c : A) : 0 ≤ P a c := (mul_pos hδ (hv a)).le.trans (hP a c)
  have big {z : A → ℝ} (hz : ∀ c, 0 ≤ z c) (a : A) : δ * v a * ∑ c, z c ≤ (P *ᵥ z) a := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hP a c) (hz c)
  obtain ⟨k1, k2⟩ := keep hv nn e y
  have l1 := (le_lo hv (y := y)).mp le_rfl
  have l2 := (hi_le hv (y := y)).mp le_rfl
  have s1 : ∑ c, (y - lo v y • v) c = ∑ c, y c - lo v y := by
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, sum]
  have s2 : ∑ c, (hi v y • v - y) c = hi v y - ∑ c, y c := by
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, sum]
  rcases le_total ((hi v y - lo v y) / 2) (∑ c, y c - lo v y) with h | h
  · have : lo v y + δ / 2 * (hi v y - lo v y) ≤ lo v (P *ᵥ y) := by
      rw [le_lo hv]
      intro a
      have b := big (z := y - lo v y • v) (fun c => by simpa using l1 c) a
      rw [s1, mulVec_sub, mulVec_smul, e] at b
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b
      have := mul_le_mul_of_nonneg_left h (mul_pos hδ (hv a)).le
      linarith
    linarith
  · have : hi v (P *ᵥ y) ≤ hi v y - δ / 2 * (hi v y - lo v y) := by
      rw [hi_le hv]
      intro a
      have b := big (z := hi v y • v - y) (fun c => by simpa using l2 c) a
      rw [s2, mulVec_sub, mulVec_smul, e] at b
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at b
      have := mul_le_mul_of_nonneg_left (show (hi v y - lo v y) / 2 ≤ hi v y - ∑ c, y c by linarith)
        (mul_pos hδ (hv a)).le
      linarith
    linarith

/-- Step 3: `N^m y → l v` with some `l > 0`, for a nonzero column `y ≥ 0`. -/
lemma iterates (sum : ∑ a, v a = 1) {N : Matrix A A ℝ} (hN : ∀ a b, 0 ≤ N a b) (e : N *ᵥ v = v)
    {k : ℕ} (hk : ∀ a b, 0 < (N ^ k) a b) {y : A → ℝ} (hy : ∀ a, 0 ≤ y a) (hy0 : 0 < ∑ a, y a) :
    ∃ l > 0, ∀ a, Tendsto (fun m => (N ^ m *ᵥ y) a) atTop (𝓝 (l * v a)) := by
  obtain ⟨δ, hδ, hP⟩ : ∃ δ > 0, ∀ a c, δ * v a ≤ (N ^ k) a c := by
    obtain ⟨p, hp⟩ := Finite.exists_min fun p : A × A => (N ^ k) p.1 p.2 / v p.1
    exact ⟨_, div_pos (hk _ _) (hv _), fun a c => (le_div_iff₀ (hv a)).mp (hp (a, c))⟩
  have ek (m : ℕ) : N ^ m *ᵥ v = v := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, e, ih]
  let s : ℕ → ℝ := fun m => lo v (N ^ m *ᵥ y)
  let S : ℕ → ℝ := fun m => hi v (N ^ m *ᵥ y)
  have next (m : ℕ) : N ^ (m + 1) *ᵥ y = N *ᵥ (N ^ m *ᵥ y) := by rw [mulVec_mulVec, pow_succ']
  have sm : Monotone s := monotone_nat_of_le_succ fun m => by
    simp only [s, next]; exact (keep hv hN e _).1
  have Sm : Antitone S := antitone_nat_of_succ_le fun m => by
    simp only [S, next]; exact (keep hv hN e _).2
  have l1 (m : ℕ) := (le_lo hv (y := N ^ m *ᵥ y)).mp le_rfl
  have l2 (m : ℕ) := (hi_le hv (y := N ^ m *ᵥ y)).mp le_rfl
  have sS (m : ℕ) : s m ≤ S m := by
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    exact le_of_mul_le_mul_right ((l1 m a).trans (l2 m a)) (hv a)
  have bdd : BddAbove (Set.range s) :=
    ⟨S 0, by rintro _ ⟨m, rfl⟩; exact (sS m).trans (Sm m.zero_le)⟩
  have Bdd : BddBelow (Set.range S) :=
    ⟨s 0, by rintro _ ⟨m, rfl⟩; exact (sm m.zero_le).trans (sS m)⟩
  have ls := tendsto_atTop_ciSup sm bdd
  have lS := tendsto_atTop_ciInf Sm Bdd
  -- the difference tends to `0`
  have eq : ⨅ m, S m = ⨆ m, s m := by
    have d := lS.sub ls
    have d' : Tendsto (fun m => S (k + m) - s (k + m)) atTop (𝓝 ((⨅ m, S m) - ⨆ m, s m)) := by
      have := d.comp (tendsto_add_atTop_nat k)
      simpa [Function.comp_def, add_comm] using this
    have c := le_of_tendsto_of_tendsto' d' (d.const_mul (1 - δ / 2)) fun m => by
      have := contract hv sum hδ hP (ek k) (N ^ m *ᵥ y)
      rwa [mulVec_mulVec, ← _root_.pow_add] at this
    have nn : 0 ≤ (⨅ m, S m) - ⨆ m, s m :=
      ge_of_tendsto' d fun m => sub_nonneg.mpr (sS m)
    nlinarith
  refine ⟨⨆ m, s m, ?_, fun a => ?_⟩
  · refine lt_of_lt_of_le (mul_pos hδ hy0) (le_trans ?_ (le_ciSup bdd k))
    rw [le_lo hv]
    intro a
    calc δ * (∑ c, y c) * v a = ∑ c, δ * v a * y c := by rw [← Finset.mul_sum]; ring
      _ ≤ _ := Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hP a c) (hy c)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le (ls.mul_const (v a)) ?_
      (fun m => l1 m a) (fun m => l2 m a)
    rw [← eq]
    exact lS.mul_const (v a)

/-- Step 3: the quotients converge to `v`, whatever nonzero column `y ≥ 0` one begins with. -/
lemma quotients (sum : ∑ a, v a = 1) {M : Matrix A A ℝ} (hM : ∀ a b, 0 ≤ M a b) {r : ℝ}
    (hr : 0 < r) (e : M *ᵥ v = r • v) {k : ℕ} (hk : ∀ a b, 0 < (M ^ k) a b) {y : A → ℝ}
    (hy : ∀ a, 0 ≤ y a) (hy0 : 0 < ∑ a, y a) (a : A) :
    Tendsto (fun m => (M ^ m *ᵥ y) a / ∑ c, (M ^ m *ᵥ y) c) atTop (𝓝 (v a)) := by
  let N := r⁻¹ • M
  have Nm (m : ℕ) : N ^ m = (r⁻¹) ^ m • M ^ m := smul_pow _ _ _
  obtain ⟨l, hl, lim⟩ := iterates hv sum (N := N) (k := k)
    (fun a b => mul_nonneg (inv_pos.mpr hr).le (hM a b))
    (by rw [smul_mulVec, e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])
    (fun a b => by rw [Nm]; exact mul_pos (pow_pos (inv_pos.mpr hr) _) (hk a b)) hy hy0
  have q := (lim a).div (tendsto_finsetSum Finset.univ fun c _ => lim c)
    (by rw [← Finset.mul_sum, sum, mul_one]; exact hl.ne')
  rw [← Finset.mul_sum, sum, mul_one, mul_div_cancel_left₀ _ hl.ne'] at q
  refine q.congr fun m => ?_
  simp only [Nm, smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (pow_pos (inv_pos.mpr hr) m).ne'

/-- Step 3: `v` is unique. For another such column `v'` the quotients are all equal to `v'`. -/
lemma unique (sum : ∑ a, v a = 1) {M : Matrix A A ℝ} (hM : ∀ a b, 0 ≤ M a b) {r : ℝ}
    (hr : 0 < r) (e : M *ᵥ v = r • v) {k : ℕ} (hk1 : 1 ≤ k) (hk : ∀ a b, 0 < (M ^ k) a b) {v' : A → ℝ}
    (hv' : ∀ a, 0 < v' a) (sum' : ∑ a, v' a = 1) {r' : ℝ} (e' : M *ᵥ v' = r' • v') : v' = v := by
  have em (m : ℕ) : M ^ m *ᵥ v' = r' ^ m • v' := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mulVec_mulVec, e', mulVec_smul, ih, smul_smul, ← pow_succ']
  have nz : r' ≠ 0 := by
    rintro rfl
    obtain ⟨a⟩ := (inferInstance : Nonempty A)
    have z : (M ^ k *ᵥ v') a = 0 := by
      rw [em, zero_pow (by omega)]; simp
    exact (Finset.sum_pos (fun c _ => mul_pos (hk a c) (hv' c)) Finset.univ_nonempty).ne' z
  funext a
  refine tendsto_nhds_unique (tendsto_const_nhds.congr fun m => ?_)
    (quotients hv sum hM hr e hk (fun a => (hv' a).le) (sum' ▸ one_pos) a)
  simp only [em, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum', mul_one]
  exact (mul_div_cancel_left₀ _ (pow_ne_zero m nz)).symm

end Contraction
end Eigenvector

/-! ### Steps 4 and 5: whole blocks -/

section Blocks
variable {A : Type*} {B : A → List A} {x : ℕ → A}

/-- The place at which the block with the number `n` begins. -/
def cut (B : A → List A) (x : ℕ → A) (n : ℕ) : ℕ := ((word x 0 n).flatMap B).length

lemma cut_succ (n : ℕ) : cut B x (n + 1) = cut B x n + (B (x n)).length := by
  simp only [cut, word_succ, List.flatMap_append, List.length_append, List.flatMap_singleton,
    Nat.cast_id, zero_add]

/-- `x = B(x_0) B(x_1) ⋯`. -/
lemma block (hx : ∀ n, word x 0 (cut B x n) = (word x 0 n).flatMap B) (n : ℕ) :
    word x (cut B x n) (B (x n)).length = B (x n) := by
  have h := hx (n + 1)
  rw [cut_succ, word_add, hx, word_succ, List.flatMap_append, List.flatMap_singleton] at h
  simpa using List.append_cancel_left h

/-- The last cut before or at the place `k`. -/
lemma stop (hB : ∀ b, B b ≠ []) {Λ : ℕ} (hΛ : ∀ b, (B b).length ≤ Λ) (k : ℕ) :
    ∃ i, cut B x i ≤ k ∧ k < cut B x (i + 1) ∧ cut B x (i + 1) ≤ cut B x i + Λ := by
  have ex : ∃ i, k < cut B x i :=
    ⟨k + 1, by
      have := length_flatMap_ge hB (word x 0 (k + 1))
      rwa [length_word] at this⟩
  classical
  obtain ⟨i, hi⟩ : ∃ i, Nat.find ex = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec ex
    rw [h] at this
    simp [cut] at this
  refine ⟨i, not_lt.mp (Nat.find_min ex (by omega)), hi ▸ Nat.find_spec ex, ?_⟩
  rw [cut_succ]
  exact Nat.add_le_add_left (hΛ _) _

lemma cut_mono : Monotone (cut B x) :=
  monotone_nat_of_le_succ fun n => by rw [cut_succ]; exact Nat.le_add_right _ _

/-- Step 4: if in all blocks the frequency of `a` is almost `ν`, then the number of the letters
`a` in a word of length `n` differs from `nν` by at most `ηn + 2Λ`. -/
lemma whole [DecidableEq A] (hB : ∀ b, B b ≠ [])
    (hx : ∀ n, word x 0 (cut B x n) = (word x 0 n).flatMap B) {Λ : ℕ}
    (hΛ : ∀ b, (B b).length ≤ Λ) {a : A} {ν η : ℝ} (h0 : 0 ≤ ν) (h1 : ν ≤ 1) (hη : 0 ≤ η)
    (h : ∀ b, |((B b).count a : ℝ) - (B b).length * ν| ≤ η * (B b).length) (k n : ℕ) :
    |((word x k n).count a : ℝ) - n * ν| ≤ η * n + 2 * Λ := by
  -- the trivial bound for a piece
  have piece (k n : ℕ) : |((word x k n).count a : ℝ) - n * ν| ≤ n := by
    have c : ((word x k n).count a : ℝ) ≤ n := by
      exact_mod_cast (List.count_le_length (a := a) (l := word x k n)).trans (length_word x k n).le
    have c0 : (0 : ℝ) ≤ (word x k n).count a := Nat.cast_nonneg _
    have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  have split (k m n : ℕ) : ((word x k (m + n)).count a : ℝ) - (m + n : ℕ) * ν =
      ((word x k m).count a - m * ν) + ((word x (k + m) n).count a - n * ν) := by
    rw [word_add, List.count_append]
    push_cast
    ring
  -- whole blocks
  have mid (i t : ℕ) : ∀ l, cut B x (i + t) = cut B x i + l →
      |((word x (cut B x i) l).count a : ℝ) - l * ν| ≤ η * l := by
    induction t with
    | zero =>
      intro l hl
      obtain rfl : l = 0 := by simpa using hl
      simp
    | succ t ih =>
      intro l hl
      obtain ⟨l', hl'⟩ := Nat.exists_eq_add_of_le (cut_mono (B := B) (x := x) (Nat.le_add_right i t))
      rw [← add_assoc, cut_succ, hl', add_assoc] at hl
      obtain rfl := Nat.add_left_cancel hl
      rw [split, ← hl', block hx]
      refine (abs_add_le _ _).trans ?_
      have := ih l' hl'
      have := h (x (i + t))
      push_cast
      linarith
  obtain ⟨i, i1, i2, i3⟩ := stop (x := x) hB hΛ k
  obtain ⟨j, j1, j2, j3⟩ := stop (x := x) hB hΛ (k + n)
  have pos : 0 ≤ η * n := by positivity
  rcases Nat.lt_or_ge j (i + 1) with lt | ge
  · -- the word contains no whole block between the cuts
    have := cut_mono (B := B) (x := x) (show j + 1 ≤ i + 2 by omega)
    have := cut_mono (B := B) (x := x) (show j ≤ i by omega)
    have : (n : ℝ) ≤ 2 * Λ := by exact_mod_cast (show n ≤ 2 * Λ by omega)
    linarith [piece k n]
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le i2.le
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (cut_mono (B := B) (x := x) ge)
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le j1
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ge
    obtain rfl : n = p + (l + q) := by omega
    have m := mid (i + 1) t l hl
    rw [split, split, ← hp, ← hl]
    have a1 := piece k p
    have a2 := piece (cut B x (i + 1 + t)) q
    have b1 : (p : ℝ) ≤ Λ := by exact_mod_cast (show p ≤ Λ by omega)
    have b2 : (q : ℝ) ≤ Λ := by exact_mod_cast (show q ≤ Λ by omega)
    have p0 : 0 ≤ η * p := by positivity
    have q0 : 0 ≤ η * q := by positivity
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    push_cast
    linarith

end Blocks

/-! ### The theorem -/

section Main
variable {A : Type} [Fintype A] [DecidableEq A]

/-- `M_{ab}` is the number of the letters `a` in `ζ(b)`. -/
def mat (ζ : A → List A) : Matrix A A ℝ := fun a b => ((ζ b).count a : ℝ)

lemma count_act (ζ : A → List A) (a : A) (w : List A) :
    ((act ζ w).count a : ℝ) = ∑ c, mat ζ a c * (w.count c : ℝ) := by
  induction w with
  | nil => simp [act]
  | cons b w ih =>
    rw [← List.singleton_append, act_append, List.count_append, Nat.cast_add, ih]
    simp only [List.count_append, Nat.cast_add, mul_add, Finset.sum_add_distrib]
    congr 1
    simp [act, mat, List.count_singleton]

/-- The number of the letters `a` in `ζ^m(b)` is `(M^m)_{ab}`. -/
lemma mat_pow (ζ : A → List A) (m : ℕ) (a b : A) :
    (mat ζ ^ m) a b = ((pow ζ m b).count a : ℝ) := by
  induction m generalizing a with
  | zero => 
    by_cases h : b = a
    · subst h; simp [pow]
    · simp [pow, Matrix.one_apply_ne (Ne.symm h), h]
  | succ m ih =>
    rw [pow, Function.iterate_succ_apply', ← pow, count_act, pow_succ', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun c _ => by rw [ih]

lemma sum_count (w : List A) : ∑ c, (w.count c : ℝ) = w.length := by
  induction w with
  | nil => simp
  | cons b w ih => simp [List.count_cons, Finset.sum_add_distrib, ih]

/-- The conditions in (b) on the column `v`. -/
def IsFreqVector (ζ : A → List A) (v : A → ℝ) : Prop :=
  (∀ a, 0 < v a) ∧ ∑ a, v a = 1 ∧ ∃ r : ℝ, mat ζ *ᵥ v = r • v

variable [Nontrivial A] {ζ : A → List A}

/-- Steps 2 and 3: the column `v` exists and is unique, and the quotients converge to it. -/
lemma vector (hp : Primitive ζ) :
    ∃ v, IsFreqVector ζ v ∧ (∀ v', IsFreqVector ζ v' → v' = v) ∧
      ∀ a b, Tendsto (fun m => ((pow ζ m b).count a : ℝ) / (pow ζ m b).length) atTop (𝓝 (v a)) := by
  obtain ⟨k, hk1, hk⟩ := hp
  have nn (a b : A) : 0 ≤ mat ζ a b := Nat.cast_nonneg _
  have pos (a b : A) : 0 < (mat ζ ^ k) a b := by
    rw [mat_pow]
    exact_mod_cast List.count_pos_iff.mpr (hk a b)
  obtain ⟨v, r, hv, sum, hr, e⟩ := exists_eigen (mat ζ) nn hk1 pos
  refine ⟨v, ⟨hv, sum, r, e⟩, ?_, fun a b => ?_⟩
  · rintro v' ⟨hv', sum', r', e'⟩
    exact unique hv sum nn hr e hk1 pos hv' sum' e'
  · have q := quotients hv sum nn hr e pos (y := Pi.single b 1)
      (fun c => by rw [Pi.single_apply]; split_ifs <;> norm_num) (by simp) a
    refine q.congr fun m => ?_
    simp only [mulVec_single_one, col_apply, mat_pow, sum_count]

/-- Step 4. -/
lemma frequency (hζ : ∀ b, ζ b ≠ []) (hp : Primitive ζ) {v : A → ℝ} (hv : IsFreqVector ζ v)
    {j : ℕ} (hj : 1 ≤ j) {x : ℕ → A} (hx : (image ζ)^[j] x = x) (a : A) : HasFreq x a (v a) := by
  obtain ⟨u, -, un, lim⟩ := vector hp
  obtain rfl := un v hv
  intro ε hε
  -- a multiple `m` of `j` for which the blocks are almost right
  have ev : ∀ᶠ m in atTop, ∀ b,
      |((pow ζ m b).count a : ℝ) / (pow ζ m b).length - v a| < ε / 2 :=
    eventually_all.mpr fun b => by
      simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (lim a b)) (ε / 2) (half_pos hε)
  obtain ⟨t, ht⟩ := eventually_atTop.mp ev
  have hm := ht (j * t) (Nat.le_mul_of_pos_left t hj)
  let B := pow ζ (j * t)
  obtain ⟨b₀, hb₀⟩ := Finite.exists_max fun b => (B b).length
  let Λ := (B b₀).length
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (4 * Λ / ε)
  refine ⟨n₀, fun n hn k => ?_⟩
  have le1 : v a ≤ 1 := by
    rw [← hv.2.1]
    exact Finset.single_le_sum (fun c _ => (hv.1 c).le) (Finset.mem_univ a)
  have w := whole (B := B) (x := x) (Λ := Λ) (a := a) (ν := v a) (η := ε / 2) (pow_ne hζ _)
    (blocks hζ hx t) hb₀ (hv.1 a).le le1 (half_pos hε).le (fun b => ?_) k n
  · have : 4 * Λ / ε ≤ (n : ℝ) := hn₀.trans (by exact_mod_cast hn)
    rw [div_le_iff₀ hε] at this
    linarith
  · have l : (0 : ℝ) < (B b).length := by
      exact_mod_cast List.length_pos_iff.mpr (pow_ne hζ _ b)
    have := hm b
    rw [div_sub' l.ne', abs_div, abs_of_pos l, div_lt_iff₀ l] at this
    exact this.le

omit [DecidableEq A] in
/-- Step 5. -/
lemma returning (hζ : ∀ b, ζ b ≠ []) (hp : Primitive ζ) {j : ℕ} (hj : 1 ≤ j) {x : ℕ → A}
    (hx : (image ζ)^[j] x = x) {w : List A} (hw : Occurs w x) : Returns w x := by
  obtain ⟨k, hk1, hk⟩ := hp
  obtain ⟨l, hl⟩ := hw
  -- `w` occurs in `ζ^{jm}(x_0)`
  let n := l + w.length
  have beg : word x 0 (pow ζ (j * (k * n)) (x 0)).length = pow ζ (j * (k * n)) (x 0) := by
    simpa [word_succ] using blocks hζ hx (k * n) 1
  have inA : w <:+: pow ζ (j * (k * n)) (x 0) := by
    rw [← beg]
    conv_lhs => rw [← hl]
    have := long hζ hk hj (x 0) n
    exact word_infix x l.zero_le (by omega)
  -- so it occurs in all blocks
  let B := pow ζ (j * (k * n + k))
  have inB (b : A) : w <:+: B b := by
    have h := mem_pow hζ hk (Nat.le_mul_of_pos_left k hj) (x 0) b
    obtain ⟨u, v, e⟩ := List.append_of_mem h
    have : B b = u.flatMap (pow ζ (j * (k * n))) ++ pow ζ (j * (k * n)) (x 0) ++
        v.flatMap (pow ζ (j * (k * n))) := by
      simp only [B, mul_add, pow_add, e, List.flatMap_append, List.flatMap_cons, List.append_assoc]
    exact inA.trans ⟨_, _, this.symm⟩
  obtain ⟨b₀, hb₀⟩ := Finite.exists_max fun b => (B b).length
  refine ⟨2 * (B b₀).length, fun s => ?_⟩
  obtain ⟨i, i1, i2, i3⟩ := stop (x := x) (B := B) (pow_ne hζ _) hb₀ s
  have b := block (B := B) (blocks hζ hx (k * n + k)) (i + 1)
  have c := hb₀ (x (i + 1))
  refine (inB (x (i + 1))).trans ?_
  conv_lhs => rw [← b]
  exact word_infix x i2.le (by omega)

/-- `top.symbolic.substitution.proof`: for a primitive substitution `ζ` on a finite set `A` with
at least two elements, (a) some power has a fixed sequence, (b) there is exactly one positive
eigenvector `v` with the sum `1`, and in each sequence as in (a) each letter `a` has the frequency
`v_a`, uniformly in the place, (c) every word of such a sequence returns with bounded gaps. -/
theorem substitution (ζ : A → List A) (hζ : ∀ b, ζ b ≠ []) (hp : Primitive ζ) :
    (∃ j ≥ 1, ∃ x : ℕ → A, (image ζ)^[j] x = x) ∧
    ((∃! v : A → ℝ, (∀ a, 0 < v a) ∧ ∑ a, v a = 1 ∧ ∃ r : ℝ, mat ζ *ᵥ v = r • v) ∧
      ∀ v : A → ℝ, ((∀ a, 0 < v a) ∧ ∑ a, v a = 1 ∧ ∃ r : ℝ, mat ζ *ᵥ v = r • v) →
        ∀ j ≥ 1, ∀ x : ℕ → A, (image ζ)^[j] x = x → ∀ a, HasFreq x a (v a)) ∧
    ∀ j ≥ 1, ∀ x : ℕ → A, (image ζ)^[j] x = x → ∀ w, Occurs w x → Returns w x := by
  refine ⟨exists_fixed hζ hp, ⟨?_, fun v hv j hj x hx a => frequency hζ hp hv hj hx a⟩,
    fun j hj x hx w hw => returning hζ hp hj hx hw⟩
  obtain ⟨v, hv, un, -⟩ := vector hp
  exact ⟨v, hv, un⟩

end Main
end Arche.Lessons.Symbolic.Substitution
