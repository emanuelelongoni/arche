import Arche.Lessons.Next.N13QuantumA.Polynomials

/-! ana.quantum.no-promise.proof: without a promise the gain is at most a power. Decision trees, their
depth, the coefficients and the degree of a function of bits are those of logic.lower-bounds.query. -/

open scoped InnerProductSpace
open Finset
open Arche.Lessons.LowerBounds.Query (Cube bit value OfDegree deg coeff coeff_spec deg_le point)
open Arche.Lessons.Next.N13QuantumA.Methods

noncomputable section
namespace Arche.Lessons.Next.N13QuantumA.NoPromise

variable {n T : ℕ}

/-- The input `z` with all bits in `B` changed. -/
def change (z : Cube n) (B : Finset (Fin n)) : Cube n := fun i => if i ∈ B then !z i else z i

/-- `E_b ψ_x` is `ψ_x` for the right answer `b`, and 0 for the wrong one. -/
theorem outcome (M : Method n T Bool) {f : Cube n → Bool} (h : M.Always f) (x : Cube n) :
    M.E (f x) (M.final x) = M.final x ∧ M.E (!f x) (M.final x) = 0 := by
  have h0 : M.prob x (!f x) = 0 := by
    have h1 := h x
    have h2 := M.prob_sum x
    rw [Fintype.sum_bool] at h2
    cases hf : f x <;> rw [hf] at h1 <;> simp only [Bool.not_true, Bool.not_false] <;> linarith
  have h3 : M.E (!f x) (M.final x) = 0 := by
    obtain ⟨S, -, hS⟩ := exists_root (M.meas.pos (!f x))
    rw [Method.prob, (hS _).1, Complex.ofReal_re, sq_eq_zero_iff, norm_eq_zero] at h0
    rw [(hS _).2, h0, map_zero]
  refine ⟨?_, h3⟩
  have h4 := LinearMap.congr_fun M.meas.sum (M.final x)
  rw [LinearMap.sum_apply, Fintype.sum_bool] at h4
  cases hf : f x <;> rw [hf] at h3 <;> simp only [Bool.not_true, Bool.not_false] at h3 <;>
    simpa [h3] using h4

/-- Step 1. The states at the end for inputs with different values have the distance `√2`. -/
theorem step1 (M : Method n T Bool) {f : Cube n → Bool} (h : M.Always f) {x y : Cube n}
    (hxy : f x ≠ f y) : ‖M.final x - M.final y‖ ^ 2 = 2 := by
  have hy : M.E (f x) (M.final y) = 0 := by
    have : f x = !f y := by cases hx : f x <;> cases hy : f y <;> simp_all
    rw [this]; exact (outcome M h y).2
  have h0 : ⟪M.final x, M.final y⟫_ℂ = 0 := by
    rw [← (outcome M h x).1, (M.meas.pos (f x)).isSymmetric, hy, inner_zero_right]
  have := norm_sub_sq (𝕜 := ℂ) (M.final x) (M.final y)
  rw [h0, Method.final, Method.final, M.norm_state, M.norm_state] at this
  rw [Method.final, Method.final, this]
  norm_num

/-- Step 2. Part (a). -/
theorem step2 (M : Method n T Bool) {f : Cube n → Bool} (h : M.Always f) {k : ℕ}
    (B : Fin k → Finset (Fin n)) (hB : Pairwise fun l m => Disjoint (B l) (B m)) (z : Cube n)
    (hz : ∀ l, f (change z (B l)) ≠ f z) : k ≤ 2 * T ^ 2 := by
  have h1 := compare_family M (x := fun l => change z (B l)) (z := z) hB fun l i => by
    by_cases hi : i ∈ B l <;> simp [change, hi]
  simp only [step1 M h (hz _)] at h1
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have : (k : ℝ) ≤ 2 * (T : ℝ) ^ 2 := by linarith
  exact_mod_cast this

/-- The input with the answers `a` at the places in `Q` and the bits of `x` at the others. -/
def fill (Q : Finset (Fin n)) (a x : Cube n) : Cube n := fun i => if i ∈ Q then a i else x i

/-- The function of the other bits that remains when the places in `Q` have the answers `a`. -/
def rest (f : Cube n → Bool) (Q : Finset (Fin n)) (a : Cube n) : Cube n → Bool :=
  fun x => f (fill Q a x)

theorem prod_point (S B : Finset (Fin n)) :
    ∏ i ∈ S, bit (point B i) = if S ⊆ B then 1 else 0 := by
  rw [Arche.Lessons.LowerBounds.Query.prod_bit]
  simp [point, Finset.subset_iff]

/-- Step 3. If `∏_{i ∈ S} x_i` occurs in `g` with a coefficient that is not 0, and `S` is not empty,
then some non-empty `B ⊆ S` changes the value of `g` at the input 0. -/
theorem step3 (g : Cube n → Bool) {S : Finset (Fin n)} (hS : S.Nonempty) (hc : coeff g S ≠ 0) :
    ∃ B ⊆ S, B.Nonempty ∧ g (point B) ≠ g (point ∅) := by
  by_contra hcon
  push Not at hcon
  have hall (B : Finset (Fin n)) (hB : B ⊆ S) : g (point B) = g (point ∅) := by
    rcases B.eq_empty_or_nonempty with h | h
    · rw [h]
    · exact hcon B hB h
  -- all variables outside `S` are 0; what remains minus its value at 0 has the coefficients `c'`
  let c' : Finset (Fin n) → ℝ := fun R => if R ⊆ S ∧ R.Nonempty then coeff g R else 0
  have h0 : c' = 0 := by
    refine Arche.Lessons.LowerBounds.Query.unique_zero _ fun x => ?_
    let B := S.filter fun i => x i = true
    have hB : B ⊆ S := Finset.filter_subset _ _
    have e1 := coeff_spec g (point B)
    have e2 := coeff_spec g (point ∅)
    rw [hall B hB, ← e2] at e1
    have e3 : value (coeff g) (point B) - value (coeff g) (point ∅) = value c' x := by
      simp only [value]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [prod_point, prod_point, Arche.Lessons.LowerBounds.Query.prod_bit]
      have hRB : R ⊆ B ↔ R ⊆ S ∧ ∀ i ∈ R, x i = true := by
        simp only [B, Finset.subset_iff, Finset.mem_filter]
        exact ⟨fun h => ⟨fun i hi => (h hi).1, fun i hi => (h hi).2⟩, fun h i hi => ⟨h.1 hi, h.2 i hi⟩⟩
      rcases R.eq_empty_or_nonempty with h | h
      · subst h; simp [c']
      · have : ¬ R ⊆ ∅ := fun e => h.ne_empty (Finset.subset_empty.1 e)
        by_cases h1 : R ⊆ S <;> by_cases h2 : ∀ i ∈ R, x i = true <;>
          simp only [c', hRB, h1, h2, h, this, and_self, and_true, true_and, and_false, false_and,
            ite_true, ite_false] <;> ring
    rw [← e3, e1, sub_self]
  have := congrFun h0 S
  simp only [c', Finset.Subset.refl, hS, and_self, ite_true, Pi.zero_apply] at this
  exact hc this

theorem ofDegree_sum {ι : Type} (s : Finset ι) {k : ℕ} {g : ι → Cube n → ℝ}
    (h : ∀ i ∈ s, OfDegree k (g i)) : OfDegree k fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Arche.Lessons.LowerBounds.Query.ofDegree_const k 0
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem ofDegree_monomial (c : ℝ) (S : Finset (Fin n)) :
    OfDegree S.card fun x => c * ∏ i ∈ S, bit (x i) := by
  classical
  refine ⟨fun R => if R = S then c else 0, fun R hR => ?_, fun x => ?_⟩
  · have : R = S := by by_contra h; simp [h] at hR
    rw [this]
  · simp [value, ite_mul]

/-- When every product of `d + 1` variables that occurs in `g` has a variable in `U`, then after the
answers at the places in `U` have been put in, the degree is at most `d`. -/
theorem lower {g : Cube n → Bool} {d : ℕ} (hd : deg g ≤ d + 1) {U : Finset (Fin n)}
    (hU : ∀ S, coeff g S ≠ 0 → S.card = d + 1 → ¬ Disjoint S U) (a : Cube n) :
    deg (rest g U a) ≤ d := by
  classical
  refine deg_le ?_
  have e (x : Cube n) : bit (rest g U a x) =
      ∑ S, (coeff g S * ∏ i ∈ S ∩ U, bit (a i)) * ∏ i ∈ S \ U, bit (x i) := by
    rw [rest, ← coeff_spec, value]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← Finset.prod_inter_mul_prod_sdiff S U, mul_assoc]
    congr 2
    · exact Finset.prod_congr rfl fun i hi => by simp [fill, (Finset.mem_inter.1 hi).2]
    · exact Finset.prod_congr rfl fun i hi => by simp [fill, (Finset.mem_sdiff.1 hi).2]
  simp only [e]
  refine ofDegree_sum _ fun S _ => ?_
  by_cases h0 : coeff g S = 0
  · simpa [h0] using Arche.Lessons.LowerBounds.Query.ofDegree_const d 0
  refine (ofDegree_monomial _ _).mono ?_
  have h1 : S.card ≤ d + 1 :=
    (Finset.le_sup (f := Finset.card) (by simpa using h0)).trans hd
  rcases Nat.lt_or_ge S.card (d + 1) with h2 | h2
  · exact (Finset.card_le_card Finset.sdiff_subset).trans (by omega)
  · obtain ⟨i, hi, hiU⟩ := Finset.not_disjoint_iff.1 (hU S h0 (le_antisymm h1 h2))
    have : (S \ U).card < S.card := Finset.card_lt_card
      ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.1 (h hi)).2 hiU⟩
    omega

/-- Step 4. If the function that remains has the degree at most `d + 1`, there are at most
`2T²(d+1)` places such that every answer to them lowers the degree to at most `d`. -/
theorem step4 (M : Method n T Bool) {f : Cube n → Bool} (h : M.Always f) (Q : Finset (Fin n))
    (a : Cube n) {d : ℕ} (hd : deg (rest f Q a) ≤ d + 1) :
    ∃ U : Finset (Fin n), U.card ≤ 2 * T ^ 2 * (d + 1) ∧ ∀ b, deg (rest (rest f Q a) U b) ≤ d := by
  classical
  set g := rest f Q a with hg
  -- families of disjoint sets that belong to products of the highest degree
  let F : Finset (Finset (Finset (Fin n))) := univ.filter fun 𝒮 =>
    (∀ S ∈ 𝒮, coeff g S ≠ 0 ∧ S.card = d + 1) ∧ (𝒮 : Set (Finset (Fin n))).PairwiseDisjoint id
  obtain ⟨𝒮, h𝒮, hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅, by simp [F]⟩
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 h𝒮).2
  have hne (S : Finset (Fin n)) (hS : S.card = d + 1) : S.Nonempty := Finset.card_pos.1 (by omega)
  -- there are at most `2T²` of them, by part (a)
  have hk : 𝒮.card ≤ 2 * T ^ 2 := by
    let S (l : Fin 𝒮.card) : Finset (Fin n) := 𝒮.equivFin.symm l
    have hS (l) : S l ∈ 𝒮 := (𝒮.equivFin.symm l).2
    choose B hB _ hv using fun l => step3 g (hne _ (h1 _ (hS l)).2) (h1 _ (hS l)).1
    refine step2 M h (fun l => B l \ Q) (fun l m hlm => ?_) (fill Q a (point ∅)) fun l => ?_
    · have : S l ≠ S m := fun e => hlm (𝒮.equivFin.symm.injective (Subtype.ext e))
      exact (h2 (hS l) (hS m) this).mono (Finset.sdiff_subset.trans (hB l))
        (Finset.sdiff_subset.trans (hB m))
    · have : change (fill Q a (point ∅)) (B l \ Q) = fill Q a (point (B l)) := by
        funext i
        by_cases hi : i ∈ Q <;> by_cases hi' : i ∈ B l <;> simp [change, fill, point, hi, hi']
      rw [this]
      exact hv l
  refine ⟨𝒮.biUnion id, ?_, fun b => lower hd (fun S hS hc hdis => ?_) b⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ (d + 1) fun S hS => (h1 S hS).2.le).trans ?_
    gcongr
  · -- otherwise `S` could be added to the family
    have hdis' (R) (hR : R ∈ 𝒮) : Disjoint S R :=
      hdis.mono_right (Finset.subset_biUnion_of_mem id hR)
    have hnot : S ∉ 𝒮 := fun hS' => (hne S hc).ne_empty (disjoint_self.1 (hdis' S hS'))
    have := hmax (insert S 𝒮) (by
      refine Finset.mem_filter.2 ⟨mem_univ _, ?_, ?_⟩
      · intro R hR
        rcases Finset.mem_insert.1 hR with rfl | hR
        · exact ⟨hS, hc⟩
        · exact h1 R hR
      · rw [Finset.coe_insert]
        exact h2.insert fun R hR _ => hdis' R hR)
    rw [Finset.card_insert_of_notMem hnot] at this
    omega

theorem rest_rest (f : Cube n → Bool) (Q U : Finset (Fin n)) (a b : Cube n) :
    ∃ a', rest (rest f Q a) U b = rest f (Q ∪ U) a' := by
  refine ⟨fill Q a b, funext fun x => congrArg f (funext fun i => ?_)⟩
  by_cases hi : i ∈ Q <;> by_cases hi' : i ∈ U <;> simp [fill, hi, hi']

/-- A function of degree 0 is constant. -/
theorem constant {g : Cube n → Bool} (h : deg g ≤ 0) (x y : Cube n) : g x = g y := by
  have e (z : Cube n) : bit (g z) = coeff g ∅ := by
    rw [← coeff_spec, value, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      have : coeff g S = 0 := by
        by_contra h0
        have := (Finset.le_sup (f := Finset.card) (by simpa using h0)).trans h
        exact hS (Finset.card_eq_zero.1 (Nat.le_zero.1 this))
      simp [this]
    · simp
  have := (e x).trans (e y).symm
  cases hx : g x <;> cases hy : g y <;> simp_all [bit]

/-- Step 5. Repeat the fourth step until the degree is 0. -/
theorem step5 (M : Method n T Bool) {f : Cube n → Bool} (h : M.Always f) (d : ℕ) :
    ∀ (Q : Finset (Fin n)) (a : Cube n), deg (rest f Q a) ≤ d →
      ∃ t : Arche.Lessons.LowerBounds.Query.Tree n, t.Computes (rest f Q a) ∧
        t.depth ≤ ∑ e ∈ range d, 2 * T ^ 2 * (e + 1) := by
  classical
  induction d with
  | zero =>
    intro Q a hd
    exact ⟨.leaf (rest f Q a a), fun x => constant hd _ _, by
      simp [Arche.Lessons.LowerBounds.Query.Tree.depth]⟩
  | succ d ih =>
    intro Q a hd
    obtain ⟨U, hU, hlow⟩ := step4 M h Q a hd
    have ht (b : Cube n) : ∃ t : Arche.Lessons.LowerBounds.Query.Tree n,
        t.Computes (rest (rest f Q a) U b) ∧ t.depth ≤ ∑ e ∈ range d, 2 * T ^ 2 * (e + 1) := by
      obtain ⟨a', ha'⟩ := rest_rest f Q U a b
      rw [ha']
      exact ih _ _ (ha' ▸ hlow b)
    choose t ht hdep using ht
    -- ask for the places in `U`, and go on with the tree for the answers
    refine ⟨Arche.Lessons.LowerBounds.Query.ask U.toList t a, fun x => ?_, ?_⟩
    · rw [Arche.Lessons.LowerBounds.Query.ask_eval, ht]
      simp only [Finset.mem_toList]
      refine congrArg (rest f Q a) (funext fun i => ?_)
      by_cases hi : i ∈ U <;> simp [fill, hi]
    · refine (Arche.Lessons.LowerBounds.Query.ask_depth _ _ _ _ hdep).trans ?_
      rw [Finset.length_toList, Finset.sum_range_succ, add_comm]
      gcongr

theorem total (T : ℕ) : ∑ e ∈ range (2 * T), 2 * T ^ 2 * (e + 1) = 4 * T ^ 4 + 2 * T ^ 3 := by
  have h (m : ℕ) : 2 * ∑ e ∈ range m, (e + 1) = m * (m + 1) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  rw [← Finset.mul_sum, mul_comm 2, mul_assoc, h]
  ring

/-- ana.quantum.no-promise.proof. -/
theorem no_promise (_hn : 1 ≤ n) (_hT : 1 ≤ T) (f : Cube n → Bool) {A : Type} [Fintype A]
    (M' : Method n T A) (bits : Bool ↪ A) (h' : M'.AlwaysBit bits f) :
    (∀ (k : ℕ) (B : Fin k → Finset (Fin n)), (Pairwise fun l m => Disjoint (B l) (B m)) →
      ∀ z : Cube n, (∀ l, f (change z (B l)) ≠ f z) → k ≤ 2 * T ^ 2) ∧
    ∃ t : Arche.Lessons.LowerBounds.Query.Tree n, t.Computes f ∧ t.depth ≤ 4 * T ^ 4 + 2 * T ^ 3 := by
  have h := Method.toBit_always h'
  set M := M'.toBit bits
  refine ⟨fun k B hB z hz => step2 M h B hB z hz, ?_⟩
  have e : rest f ∅ (fun _ => false) = f := funext fun x => congrArg f (funext fun i => by simp [fill])
  have := step5 M h (2 * T) ∅ (fun _ => false) (by rw [e]; exact Polynomials.step3 M f h)
  rwa [e, total] at this

end Arche.Lessons.Next.N13QuantumA.NoPromise
