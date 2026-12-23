import Arche.Lessons.RealClosed.SturmLocal

/-! # Counting roots with signs (logic.real.sturm.proof) -/

open Polynomial Filter Topology
namespace Arche.Lessons.RealClosed.Sturm
open Shared Closed SturmChain SturmLocal

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### Step 4: from one root to the next -/

/-- A function that is constant on the intervals without a point of the finite set `Z`, and constant
near each point, has the same value everywhere. -/
lemma eq_of_near [TopologicalSpace R] [OrderTopology R] {β : Type*} (F : R → β) (Z : Finset R)
    (h1 : ∀ x y, x ≤ y → (∀ z ∈ Z, x ≤ z → ¬ z ≤ y) → F x = F y)
    (h2 : ∀ c, ∀ᶠ x in 𝓝 c, F x = F c) (n : ℕ) :
    ∀ a b, a ≤ b → (Z.filter fun z => a ≤ z ∧ z ≤ b).card = n → F a = F b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a b hab hn
  rcases (Z.filter fun z => a ≤ z ∧ z ≤ b).eq_empty_or_nonempty with he | hne
  · exact h1 a b hab fun z hz h h' =>
      Finset.notMem_empty z (he ▸ Finset.mem_filter.2 ⟨hz, h, h'⟩)
  -- The first point `z` of `Z` in the interval.
  set z := (Z.filter fun z => a ≤ z ∧ z ≤ b).min' hne with hzdef
  have hz := Finset.mem_filter.1 (Finset.min'_mem _ hne)
  rw [← hzdef] at hz
  obtain ⟨hzZ, haz, hzb⟩ := hz
  have hmin : ∀ w ∈ Z, a ≤ w → w ≤ b → z ≤ w := fun w hw h h' =>
    Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hw, h, h'⟩)
  have left : F a = F z := by
    rcases haz.eq_or_lt with h | h
    · rw [h]
    obtain ⟨x, hx, hxa, hxz⟩ :=
      (((h2 z).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT h)).exists
    rw [← hx]
    exact h1 a x hxa.le fun w hw h h' => absurd (hmin w hw h (h'.trans (hxz.le.trans hzb)))
      (not_le.2 (h'.trans_lt hxz))
  rw [left]
  rcases hzb.eq_or_lt with h | h
  · rw [h]
  obtain ⟨y, hy, hyz, hyb⟩ :=
    (((h2 z).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT h)).exists
  rw [← hy]
  refine ih _ ?_ y b hyb.le rfl
  rw [← hn]
  refine Finset.card_lt_card ⟨fun w hw => ?_, fun hsub => ?_⟩
  · rw [Finset.mem_filter] at hw ⊢
    exact ⟨hw.1, haz.trans (hyz.le.trans hw.2.1), hw.2.2⟩
  · have := hsub (Finset.mem_filter.2 ⟨hzZ, haz, hzb⟩)
    exact absurd (Finset.mem_filter.1 this).2.1 (not_le.2 hyz)

omit [IsStrictOrderedRing R] in
lemma share_near [TopologicalSpace R] [OrderTopology R] (g : R[X]) {c d : R} (h : c ≠ d) :
    ∀ᶠ x in 𝓝 d, share g c x = share g c d := by
  rcases h.lt_or_gt with h | h
  · filter_upwards [lt_mem_nhds h] with x hx
    simp [share, h, h.not_gt, hx, (show c < x from hx).not_gt]
  · filter_upwards [gt_mem_nhds h] with x hx
    simp [share, h, (show x < c from hx)]

lemma changes_eval_eq (f g : R[X]) {G : R[X]} {H : List R[X]} (he : chain f g = H.map (G * ·))
    {x : R} (hx : f.eval x ≠ 0) : V f g x = W H x := by
  have hG : G.eval x ≠ 0 := by
    intro hG
    cases H with
    | nil => simp [chain] at he
    | cons h₀ l =>
      have : f = G * h₀ := (List.cons.inj he).1
      exact hx (by rw [this, eval_mul, hG, zero_mul])
  have h := changes_mul hG (H.map (eval x)) 0
  rw [mul_zero] at h
  rw [V, W, he, ← h, List.map_map, List.map_map]
  congr 2
  funext h
  simp

/-- The sum over all roots `c` of `f`. -/
lemma V_sub_V [IsRealClosed R] {f : R[X]} (g : R[X]) (hf : f ≠ 0) {a b : R} (hab : a ≤ b)
    (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0) :
    (V f g a : ℤ) - V f g b = ∑ c ∈ f.roots.toFinset, (share g c a - share g c b) := by
  classical
  let _ : TopologicalSpace R := Preorder.topology R
  have : OrderTopology R := ⟨rfl⟩
  obtain ⟨G, H, hG0, hH, he, hG⟩ := exists_reduced f (derivative f * g) (Or.inl hf)
  change chain f g = H.map (G * ·) at he
  rw [changes_eval_eq f g he ha, changes_eval_eq f g he hb, Finset.sum_sub_distrib]
  have hH0 : ∀ h ∈ H, h ≠ 0 := by
    rintro _ h rfl
    exact ne_zero_of_mem_chain hf g 0 (he ▸ List.mem_map.2 ⟨0, h, mul_zero G⟩) rfl
  have hroots : ∀ c, c ∈ f.roots.toFinset ↔ f.eval c = 0 := fun c => by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot]
  have key := eq_of_near (fun x => (W H x : ℤ) - ∑ c ∈ f.roots.toFinset, share g c x)
    (H.toFinset.biUnion (fun h => h.roots.toFinset) ∪ f.roots.toFinset) ?_ ?_ _ a b hab rfl
  · linarith
  · -- No member has a root in the interval: all signs stay the same.
    intro x y hxy hZ
    have e1 : W H x = W H y := by
      refine changes_congr H _ _ (fun h hh => sign_eq_of_no_root hxy fun c h1 h2 h3 => ?_) rfl
      refine hZ c (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨h, by simpa using hh, ?_⟩)) h1 h2
      rw [Multiset.mem_toFinset, mem_roots (hH0 h hh)]
      exact h3
    have e2 : ∀ c ∈ f.roots.toFinset, share g c x = share g c y := by
      intro c hc
      rcases lt_or_ge c x with h | h
      · simp [share, h, h.not_gt, h.trans_le hxy, (h.trans_le hxy).not_gt]
      · have := not_le.1 (hZ c (Finset.mem_union_right _ hc) h)
        simp [share, this, hxy.trans_lt this]
    simp only [e1, Finset.sum_congr rfl e2]
  · intro d
    have others : ∀ᶠ x in 𝓝 d, ∀ c ∈ f.roots.toFinset, c ≠ d → share g c x = share g c d := by
      rw [eventually_all_finset]
      intro c _
      by_cases h : c = d
      · exact .of_forall fun _ h' => absurd h h'
      · filter_upwards [share_near g h] with x hx _ using hx
    have hc := crossing hf hH he hG d
    split_ifs at hc with hd
    · filter_upwards [others, hc] with x hx hx'
      have hd' := (hroots d).2 hd
      rw [← Finset.add_sum_erase _ _ hd', ← Finset.add_sum_erase _ _ hd',
        Finset.sum_congr rfl fun c hc => hx c (Finset.mem_of_mem_erase hc) (Finset.ne_of_mem_erase hc)]
      have : share g d d = 0 := by simp [share]
      rw [this, ← hx']
      ring
    · filter_upwards [others, hc] with x hx hx'
      rw [hx', Finset.sum_congr rfl fun c hc => hx c hc fun h => hd ((hroots d).1 (h ▸ hc))]

/-- The first claim: only the roots between `a` and `b` contribute. -/
theorem count_between [IsRealClosed R] {f : R[X]} (g : R[X]) (hf : f ≠ 0) {a b : R} (hab : a < b)
    (ha : f.eval a ≠ 0) (hb : f.eval b ≠ 0) : (V f g a : ℤ) - V f g b =
      ({c | f.eval c = 0 ∧ 0 < g.eval c ∧ a < c ∧ c < b}.ncard : ℤ) -
      {c | f.eval c = 0 ∧ g.eval c < 0 ∧ a < c ∧ c < b}.ncard := by
  classical
  have hroots : ∀ c, c ∈ f.roots.toFinset ↔ f.eval c = 0 := fun c => by
    rw [Multiset.mem_toFinset, mem_roots hf, IsRoot]
  have e1 : {c | f.eval c = 0 ∧ 0 < g.eval c ∧ a < c ∧ c < b} =
      ((f.roots.toFinset.filter fun c => 0 < g.eval c ∧ a < c ∧ c < b : Finset R) : Set R) := by
    ext c; simp only [Finset.coe_filter, hroots]
  have e2 : {c | f.eval c = 0 ∧ g.eval c < 0 ∧ a < c ∧ c < b} =
      ((f.roots.toFinset.filter fun c => g.eval c < 0 ∧ a < c ∧ c < b : Finset R) : Set R) := by
    ext c; simp only [Finset.coe_filter, hroots]
  rw [V_sub_V g hf hab.le ha hb, e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_filter, Finset.card_filter, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hca : c ≠ a := by rintro rfl; exact ha ((hroots c).1 hc)
  have hcb : c ≠ b := by rintro rfl; exact hb ((hroots c).1 hc)
  unfold share
  rcases hca.lt_or_gt with h1 | h1 <;> rcases hcb.lt_or_gt with h2 | h2
  · simp [h1, h2, h1.not_gt, h2.not_gt]
  · exact absurd (h1.trans hab) h2.not_gt
  · simp [h1, h2, h2.not_gt]
  · simp [h1, h2, h2.not_gt]

/-- For large `|x|` all members have the signs of their highest terms. -/
lemma exists_large (l : List R[X]) (hl : ∀ p ∈ l, p ≠ 0) : ∃ M : R, 1 ≤ M ∧ ∀ p ∈ l, ∀ x, M ≤ |x| →
    SignType.sign (p.eval x) = SignType.sign (p.leadingCoeff * x ^ p.natDegree) := by
  induction l with
  | nil => exact ⟨1, le_rfl, by simp⟩
  | cons p l ih =>
    obtain ⟨M, h1, hM⟩ := ih fun q hq => hl q (by simp [hq])
    obtain ⟨N, -, hN⟩ := exists_forall_sign_eval (hl p (by simp))
    refine ⟨max M N, h1.trans (le_max_left _ _), fun q hq x hx => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hN x ((le_max_right _ _).trans hx)
    · exact hM q hq x ((le_max_left _ _).trans hx)

/-- The last claim is the case of a large interval. -/
theorem count_all [IsRealClosed R] {f : R[X]} (g : R[X]) (hf : f ≠ 0) :
    Q f g = ({c | f.eval c = 0 ∧ 0 < g.eval c}.ncard : ℤ) -
      {c | f.eval c = 0 ∧ g.eval c < 0}.ncard := by
  obtain ⟨M, h1, hM⟩ := exists_large (chain f g) (ne_zero_of_mem_chain hf g)
  have hM0 : 0 < M := by linarith
  have hfM : ∀ x, M ≤ |x| → f.eval x ≠ 0 := by
    intro x hx h
    have := hM f (by simp [chain]) x hx
    rw [h, sign_zero, eq_comm, sign_eq_zero_iff] at this
    have hx0 : x ≠ 0 := by rintro rfl; rw [abs_zero] at hx; linarith
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hf) (pow_ne_zero _ hx0) this
  have top : V f g M = VTop f g := by
    refine changes_congr _ _ _ (fun p hp => ?_) rfl
    rw [hM p hp M (le_abs_self M), sign_mul, sign_pos (pow_pos hM0 _), mul_one]
  have bot : V f g (-M) = VBot f g := by
    refine changes_congr _ _ _ (fun p hp => ?_) rfl
    rw [hM p hp (-M) (by rw [abs_neg]; exact le_abs_self M), neg_pow, ← mul_assoc, sign_mul,
      sign_pos (pow_pos hM0 _), mul_one, mul_comm]
  have hroot : ∀ c, f.eval c = 0 → -M < c ∧ c < M := by
    intro c hc
    exact abs_lt.1 (not_le.1 fun h => hfM c h hc)
  rw [Q, ← top, ← bot, count_between g hf (by linarith)
    (hfM _ (by rw [abs_neg]; exact le_abs_self M)) (hfM _ (le_abs_self M))]
  congr 3 <;> · ext c; exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hroot c h.1⟩⟩

/-- For `g = 1` the number `Q(f, 1)` is the number of the roots of `f`. -/
theorem count_roots [IsRealClosed R] {f : R[X]} (hf : f ≠ 0) :
    Q f 1 = ({c | f.eval c = 0}.ncard : ℤ) := by
  rw [count_all 1 hf]
  simp [not_lt.2 zero_le_one]

/-- logic.real.sturm.proof. Let `R` be a real closed field, `f ≠ 0` and `g` polynomials, and
`f₀ = f, f₁ = f' g, …, f_r` the chain with `f_{i-1} = qᵢ fᵢ - f_{i+1}` and `deg f_{i+1} < deg fᵢ`. For
`a < b` with `f(a) f(b) ≠ 0` the difference `V(a) - V(b)` is the number of the roots `c` of `f` between
`a` and `b` with `g(c) > 0` minus the number of those with `g(c) < 0`; for `g = 1` it is the number of
the roots between `a` and `b`. The number `Q(f, g) = V(-∞) - V(∞)` is the difference for all roots. -/
theorem sturm (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (f : R[X]) (hf : f ≠ 0) :
    (∀ (g : R[X]) (a b : R), a < b → f.eval a * f.eval b ≠ 0 →
      (V f g a : ℤ) - V f g b = ({c | f.eval c = 0 ∧ 0 < g.eval c ∧ a < c ∧ c < b}.ncard : ℤ) -
        {c | f.eval c = 0 ∧ g.eval c < 0 ∧ a < c ∧ c < b}.ncard) ∧
    (∀ a b : R, a < b → f.eval a * f.eval b ≠ 0 →
      (V f 1 a : ℤ) - V f 1 b = {c | f.eval c = 0 ∧ a < c ∧ c < b}.ncard) ∧
    ∀ g : R[X], (VBot f g : ℤ) - VTop f g = ({c | f.eval c = 0 ∧ 0 < g.eval c}.ncard : ℤ) -
      {c | f.eval c = 0 ∧ g.eval c < 0}.ncard := by
  refine ⟨fun g a b hab h => count_between g hf hab (left_ne_zero_of_mul h)
    (right_ne_zero_of_mul h), fun a b hab h => ?_, fun g => count_all g hf⟩
  rw [count_between 1 hf hab (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  simp [not_lt.2 zero_le_one]

end Arche.Lessons.RealClosed.Sturm
