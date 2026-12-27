import Arche.Lessons.Next.N13QuantumA.Polynomials

/-! ana.quantum.parity.proof: odd or even costs half of the questions. -/

open scoped InnerProductSpace
open Finset
open Arche.Lessons.LowerBounds.Query (Cube bit value OfDegree)
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.Parity

variable {n T : ℕ}

/-- `π(x)`: the sum of the bits modulo 2. -/
def odd (x : Cube n) : Bool := decide ((∑ i, (x i).toNat) % 2 = 1)

/-! ### Part (a) -/

/-- An orthonormal family can be taken to any other one by a unitary operator. -/
theorem exists_unitary {L ι : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [FiniteDimensional ℂ L] {f g : ι → L} (hf : Orthonormal ℂ f) (hg : Orthonormal ℂ g) :
    ∃ U : L ≃ₗᵢ[ℂ] L, ∀ i, U (f i) = g i := by
  let b := Module.Basis.span hf.linearIndependent
  have hb (i : ι) : (b i : L) = f i := by
    simp [b, Module.Basis.span_apply]
  have hbo : Orthonormal ℂ b := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← Submodule.norm_coe, hb]; exact hf.1 i
    · change ⟪b i, b j⟫_ℂ = 0
      rw [Submodule.coe_inner, hb, hb]; exact hf.2 hij
  let l := b.constr ℂ g
  have hl (i : ι) : l (b i) = g i := b.constr_basis ℂ g i
  let u := (l.isometryOfOrthonormal hbo (by
    rw [show l ∘ b = g from funext hl]; exact hg)).extend
  refine ⟨u.toLinearIsometryEquiv rfl, fun i => ?_⟩
  rw [← hb, ← hl]
  exact LinearIsometry.extend_apply _ (b i)

/-- The value of a table at a place, with `x_0 = 0` at the idle place. -/
def at₀ (x : Cube n) : Option (Fin n) → Bool
  | none => false
  | some i => x i

/-- `-1` for the bit 1, and `1` for the bit 0. -/
def pm (s : Bool) : ℂ := if s then -1 else 1

theorem sign_pm (x : Cube n) (p : Option (Fin n)) : sign x p = pm (at₀ x p) := by
  cases p
  · simp [sign, pm, at₀]
  · rfl

/-- The state `(e_i ± e_k)/√2`, beside a register with the content `r`. -/
def half {J : Type} [Fintype J] [DecidableEq J] (i k : Option (Fin n)) (s : Bool) (r : J) : Sp n J :=
  ((√2 : ℝ) : ℂ)⁻¹ • (EuclideanSpace.single (i, r) 1 + pm s • EuclideanSpace.single (k, r) 1)

theorem half_orthonormal {J : Type} [Fintype J] [DecidableEq J] {i k : Option (Fin n)} (h : i ≠ k) :
    Orthonormal ℂ fun q : Bool × J => half i k q.1 q.2 := by
  rw [orthonormal_iff_ite]
  have h2 : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rintro ⟨s, r⟩ ⟨s', r'⟩
  by_cases hr : r = r'
  · subst hr
    simp only [half, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, map_inv₀,
      Complex.conj_ofReal, EuclideanSpace.inner_single_left]
    generalize ((√2 : ℝ) : ℂ)⁻¹ = c at h2
    cases s <;> cases s' <;> simp [pm, h, h.symm] <;> linear_combination 2 * h2
  · simp [half, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      EuclideanSpace.inner_single_left, hr]

theorem half_zero {J : Type} [Fintype J] [DecidableEq J] (i k : Option (Fin n)) (s : Bool) {r : J}
    (ε : ℂ) {p : Option (Fin n) × J} (h : p.2 ≠ r) : (ε • half i k s r) p = 0 := by
  have h1 (q : Option (Fin n)) : p ≠ (q, r) := fun e => h (by rw [e])
  simp [half, h1]

/-- Step 1. One question gives `x_i + x_k`: the sign between the two halves is `(-1)^{x_i + x_k}`. -/
theorem step1 {J : Type} [Fintype J] [DecidableEq J] (x : Cube n) (i k : Option (Fin n)) (r : J) :
    ask x (half i k false r) = sign x i • half i k (xor (at₀ x i) (at₀ x k)) r := by
  simp only [half, map_smul, map_add, ask_basis, sign_pm]
  cases at₀ x i <;> cases at₀ x k <;> simp only [pm, Bool.xor_false, Bool.xor_true, Bool.not_true,
    Bool.not_false, ite_true, Bool.false_eq_true, ite_false] <;> module

section Pairs
variable (hn : 1 ≤ n)

/-- The first place of the pair with the number `l`. For the numbers after the last pair the choice
does not matter. -/
def first (l : ℕ) : Option (Fin n) := some (if h : 2 * l < n then ⟨2 * l, h⟩ else ⟨0, hn⟩)

/-- The second place: for odd `n` the last place forms a pair with the idle place. -/
def second (n l : ℕ) : Option (Fin n) := if h : 2 * l + 1 < n then some ⟨2 * l + 1, h⟩ else none

theorem pair_ne (l : ℕ) : first hn l ≠ second n l := by
  unfold first second
  split_ifs <;> simp

/-- The sums of the pairs with a number below `l`; the register is empty at the later places. -/
def record (x : Cube n) (l : ℕ) (i : Fin ((n + 1) / 2)) : Bool :=
  if (i : ℕ) < l then xor (at₀ x (first hn i)) (at₀ x (second n i)) else false

theorem toNat_xor (a b : Bool) : (xor a b).toNat % 2 = (a.toNat + b.toNat) % 2 := by
  cases a <;> cases b <;> rfl

/-- The sums of all pairs have the sum `π(x)`. -/
theorem record_odd (x : Cube n) : odd (record hn x ((n + 1) / 2)) = odd x := by
  let g : ℕ → ℕ := fun k => if h : k < n then (x ⟨k, h⟩).toNat else 0
  have hp : ∀ m, ∑ k ∈ range (2 * m), g k = ∑ l ∈ range m, (g (2 * l) + g (2 * l + 1)) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, ← ih, mul_add, mul_one, Finset.sum_range_succ,
        Finset.sum_range_succ, add_assoc]
  have hall : ∑ i, (x i).toNat = ∑ k ∈ range (2 * ((n + 1) / 2)), g k := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : n ≤ 2 * ((n + 1) / 2)))
      (fun k _ hk => by simp only [g, dite_eq_right (fun h => hk (mem_range.2 h))]), Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g]
  have h1 (l : Fin ((n + 1) / 2)) : (record hn x ((n + 1) / 2) l).toNat % 2 =
      (g (2 * l) + g (2 * l + 1)) % 2 := by
    have hl := l.2
    have h2 : 2 * (l : ℕ) < n := by omega
    rw [record, ite_eq_left hl, toNat_xor]
    congr 2
    · simp [first, at₀, g, h2]
    · by_cases h3 : 2 * (l : ℕ) + 1 < n <;> simp [second, at₀, g, h3]
  have : (∑ l, (record hn x ((n + 1) / 2) l).toNat) % 2 = (∑ i, (x i).toNat) % 2 := by
    rw [hall, hp, Finset.sum_range, Finset.sum_nat_mod, Finset.sum_congr rfl fun l _ => h1 l,
      ← Finset.sum_nat_mod]
  simp only [odd, this]

/-- The operator between two questions. The content of the bit `l` of the register is exchanged with
the sign of the pair `l`: this is the operator `C` of ana.quantum.look-later, which notes the outcome,
together with the operators `V_j` that prepare the next pair after each outcome. -/
theorem exists_step (l : Fin ((n + 1) / 2)) :
    ∃ U : Sp n (Fin ((n + 1) / 2) → Bool) ≃ₗᵢ[ℂ] Sp n (Fin ((n + 1) / 2) → Bool), ∀ s r,
      U (half (first hn l) (second n l) s r) =
        half (first hn (l + 1)) (second n (l + 1)) (r l) (Function.update r l s) := by
  have inj : Function.Injective fun q : Bool × (Fin ((n + 1) / 2) → Bool) =>
      (q.2 l, Function.update q.2 l q.1) := by
    rintro ⟨s, r⟩ ⟨s', r'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine Prod.ext (by simpa using congrFun h2 l) (funext fun i => ?_)
    by_cases hi : i = l
    · rw [hi]; exact h1
    · simpa [hi] using congrFun h2 i
  obtain ⟨U, hU⟩ := exists_unitary
    (half_orthonormal (J := Fin ((n + 1) / 2) → Bool) (pair_ne hn l))
    ((half_orthonormal (J := Fin ((n + 1) / 2) → Bool) (pair_ne hn (l + 1))).comp _ inj)
  exact ⟨U, fun s r => hU (s, r)⟩

/-- The method: ask for the sums of the pairs, and look at the register at the end. -/
def method : Method n ((n + 1) / 2) Bool where
  J := Fin ((n + 1) / 2) → Bool
  φ := half (first hn 0) (second n 0) false fun _ => false
  unit := (half_orthonormal (J := Fin ((n + 1) / 2) → Bool) (pair_ne hn 0)).1 (false, _)
  U
    | 0 => LinearIsometryEquiv.refl ℂ _
    | l + 1 => if h : l < (n + 1) / 2 then (exists_step hn ⟨l, h⟩).choose
        else LinearIsometryEquiv.refl ℂ _
  E := label fun p => odd p.2
  meas := label_meas _

/-- After `l` questions the register holds the sums of the first `l` pairs. -/
theorem state_eq (x : Cube n) (l : ℕ) (hl : l ≤ (n + 1) / 2) : ∃ ε : ℂ,
    (method hn).state x l = ε • half (first hn l) (second n l) false (record hn x l) := by
  induction l with
  | zero => exact ⟨1, by rw [one_smul]; rfl⟩
  | succ l ih =>
    obtain ⟨ε, h⟩ := ih (by omega)
    have hl' : l < (n + 1) / 2 := by omega
    refine ⟨ε * sign x (first hn l), ?_⟩
    have hU : (method hn).U (l + 1) = (exists_step hn ⟨l, hl'⟩).choose := dite_eq_left hl'
    rw [Method.state, h, hU]
    change (exists_step hn ⟨l, hl'⟩).choose
      (ask x (ε • half (first hn l) (second n l) false (record hn x l))) = _
    rw [map_smul, step1, map_smul, map_smul, smul_smul, (exists_step hn ⟨l, hl'⟩).choose_spec]
    congr 2
    · simp [record]
    · funext i
      by_cases hi : i = ⟨l, hl'⟩
      · subst hi; simp [record]
      · have : (i : ℕ) ≠ l := fun e => hi (Fin.ext e)
        have e : (i : ℕ) < l + 1 ↔ (i : ℕ) < l := by omega
        simp [hi, record, e]

/-- Step 2. Part (a). -/
theorem step2 : (method hn).Always odd := by
  intro x
  obtain ⟨ε, h⟩ := state_eq hn x _ le_rfl
  have hE : (method hn).E (odd x) ((method hn).final x) = (method hn).final x := by
    ext p
    change (if odd p.2 = odd x then (method hn).final x p else 0) = _
    split_ifs with hp
    · rfl
    · have h1 : p.2 ≠ record hn x ((n + 1) / 2) := fun e => hp (by rw [e, record_odd])
      rw [Method.final, h]
      exact (half_zero (J := Fin ((n + 1) / 2) → Bool) _ _ _ ε h1).symm
  rw [Method.prob, hE]
  have := inner_self_eq_norm_sq (𝕜 := ℂ) ((method hn).final x)
  rw [Method.final, Method.norm_state, one_pow] at this
  exact this

end Pairs

/-! ### Parts (b) and (c) -/

/-- `(-1)^{π(x)}`. -/
def sgn (x : Cube n) : ℝ := (-1) ^ (∑ i, (x i).toNat)

theorem sgn_odd (x : Cube n) : sgn x = if odd x then -1 else 1 := by
  unfold sgn odd
  rcases Nat.mod_two_eq_zero_or_one (∑ i, (x i).toNat) with h | h
  · rw [(Nat.even_iff.2 h).neg_one_pow]; simp [h]
  · rw [(Nat.odd_iff.2 h).neg_one_pow]; simp [h]

/-- The table with the bit at the place `i` changed. -/
def flip (i : Fin n) (x : Cube n) : Cube n := Function.update x i (!x i)

theorem flip_flip (i : Fin n) (x : Cube n) : flip i (flip i x) = x := by simp [flip]

/-- Tables that differ only at the place `i` have different signs. -/
theorem sgn_flip (i : Fin n) (x : Cube n) : sgn (flip i x) = -sgn x := by
  have e (y : Cube n) : sgn y = (-1) ^ (y i).toNat * ∏ j ∈ univ.erase i, (-1 : ℝ) ^ (y j).toNat := by
    rw [sgn, ← Finset.prod_pow_eq_pow_sum, Finset.mul_prod_erase univ (fun i => (-1 : ℝ) ^ (y i).toNat) (mem_univ i)]
  rw [e, e x, Finset.prod_congr rfl fun j hj => by
    rw [flip, Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  cases h : x i <;> simp [flip, h]

/-- If the tables form pairs with opposite values, the sum is 0. -/
theorem cancel {g : Cube n → Cube n} (hg : ∀ x, g (g x) = x) {f : Cube n → ℝ}
    (h : ∀ x, f (g x) = -f x) : ∑ x, f x = 0 := by
  have : ∑ x, f (g x) = ∑ x, f x := Equiv.sum_comp ⟨g, g, hg, hg⟩ f
  simp only [h, Finset.sum_neg_distrib] at this
  linarith

/-- Step 3. A polynomial of degree less than `n` has the sum 0 against `(-1)^π`. -/
theorem step3 {k : ℕ} (hk : k < n) {p : Cube n → ℝ} (hp : OfDegree k p) : ∑ x, sgn x * p x = 0 := by
  obtain ⟨c, hc, h⟩ := hp
  simp only [← h, value, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases h0 : c S = 0
  · simp [h0]
  -- some `x_i` does not occur
  obtain ⟨i, hi⟩ : ∃ i, i ∉ S := by
    by_contra hS
    push Not at hS
    have : S = univ := Finset.eq_univ_iff_forall.2 hS
    have := hc S h0
    simp_all
    omega
  refine cancel (flip_flip i) fun x => ?_
  have : ∏ j ∈ S, bit (flip i x j) = ∏ j ∈ S, bit (x j) := Finset.prod_congr rfl fun j hj => by
    rw [flip, Function.update_of_ne fun e : j = i => hi (e ▸ hj)]
  rw [sgn_flip, this]
  ring

/-- Step 4. Part (b). -/
theorem step4 (M : Method n T Bool) (hT : 2 * T < n) :
    (1 / 2 ^ n : ℝ) * ∑ x, M.prob x (odd x) = 1 / 2 := by
  have h (b : Bool) := step3 hT (Polynomials.step2 M b)
  have e (x : Cube n) : M.prob x (odd x) =
      1 / 2 + 1 / 2 * (sgn x * M.prob x false - sgn x * M.prob x true) := by
    have hs := M.prob_sum x
    rw [Fintype.sum_bool] at hs
    rw [sgn_odd]
    cases odd x <;> simp <;> linarith
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, h, h]
  simp

/-- Step 5. For fixed coins the method is right for exactly half of the tables. -/
theorem step5 (t : Tree (Fin n) Bool) (ht : t.depth < n) :
    ∑ x, (if t.eval x = odd x then 1 else 0 : ℝ) = 2 ^ n / 2 := by
  -- a place that has not been asked for on the path of `x`; it depends only on the path
  have hex (x : Cube n) : (univ \ t.path x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have := t.path_card x; omega
  let i (x : Cube n) : Fin n := (univ \ t.path x).min' (hex x)
  have hi (x : Cube n) : i x ∉ t.path x := (Finset.mem_sdiff.1 (Finset.min'_mem _ (hex x))).2
  let g (x : Cube n) : Cube n := flip (i x) x
  have hs (x : Cube n) : t.eval (g x) = t.eval x ∧ t.path (g x) = t.path x :=
    t.path_same x (g x) fun j hj => Function.update_of_ne (fun e : j = i x => hi x (e ▸ hj)) _ _
  have hii (x : Cube n) : i (g x) = i x := by simp only [i, (hs x).2]
  have hg (x : Cube n) : g (g x) = x := by
    change flip (i (g x)) (flip (i x) x) = x
    rw [hii, flip_flip]
  have h0 := cancel hg (f := fun x => sgn x * if t.eval x then -1 else 1) fun x => by
    change sgn (flip (i x) x) * _ = _
    rw [(hs x).1, sgn_flip]; ring
  have e (x : Cube n) : (if t.eval x = odd x then 1 else 0 : ℝ) =
      1 / 2 + 1 / 2 * (sgn x * if t.eval x then -1 else 1) := by
    rw [sgn_odd]
    cases odd x <;> cases t.eval x <;> norm_num
  simp only [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h0]
  simp [div_eq_mul_inv]

theorem ceil_half (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  refine le_antisymm (Nat.ceil_le.2 ?_) ?_
  · rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n ≤ (n + 1) / 2 * 2)
  · have h := Nat.le_ceil ((n : ℝ) / 2)
    rw [div_le_iff₀ (by norm_num)] at h
    have : n ≤ ⌈(n : ℝ) / 2⌉₊ * 2 := by exact_mod_cast h
    omega

/-- ana.quantum.parity.proof. -/
theorem parity (hn : 1 ≤ n) :
    (∃ M : Method n ⌈(n : ℝ) / 2⌉₊ Bool, M.Always odd) ∧
    (∀ (T : ℕ) (M : Method n T Bool), 2 * T < n →
      (1 / 2 ^ n : ℝ) * ∑ x, M.prob x (odd x) = 1 / 2) ∧
    (∀ t : Tree (Fin n) Bool, t.depth ≤ n - 1 →
      (1 / 2 ^ n : ℝ) * ∑ x, (if t.eval x = odd x then 1 else 0 : ℝ) = 1 / 2) ∧
    ∀ M : Coins (Fin n) Bool (n - 1), (1 / 2 ^ n : ℝ) * ∑ x, M.prob x (odd x) = 1 / 2 := by
  refine ⟨?_, fun T M => step4 M, fun t ht => ?_, fun M => ?_⟩
  · rw [ceil_half]; exact ⟨method hn, step2 hn⟩
  · rw [step5 t (by omega)]; field_simp
  · simp only [Coins.prob]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun ω _ => by
      rw [step5 (M.tree ω) (by have := M.depth ω; omega)], ← Finset.sum_mul, M.sum]
    field_simp

end Arche.Lessons.Next.N13QuantumA.Parity
