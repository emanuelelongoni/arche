import Mathlib

/-! Step 1 of geo.polytopes.euler.proof-by-additivity: an additive measure with the value `1` for
each nonempty compact convex set. -/

open Set Filter Topology
namespace Arche.Lessons.Polytopes.Hadwiger

/-- The function `1_K`. -/
noncomputable def ind {X : Type*} (K : Set X) : X → ℝ := K.indicator 1

lemma ind_mem {X : Type*} {K : Set X} {x : X} (h : x ∈ K) : ind K x = 1 := by
  simp [ind, h]

lemma ind_notMem {X : Type*} {K : Set X} {x : X} (h : x ∉ K) : ind K x = 0 := by
  simp [ind, h]

/-- The member of the sum at `t`: the value of `g` minus its limit from the right. -/
noncomputable def drop (g : ℝ → ℝ) (t : ℝ) : ℝ := g t - limUnder (𝓝[>] t) g

/-- The sum over all `t` of `g(t) - lim_{s ↓ t} g(s)`. -/
noncomputable def jump (g : ℝ → ℝ) : ℝ := ∑ᶠ t, drop g t

/-- The measure `χ`, by induction on the dimension. The planes are those of the constant values of
the first coordinate. -/
noncomputable def chi : (n : ℕ) → ((Fin n → ℝ) → ℝ) → ℝ
  | 0, f => f 0
  | n + 1, f => jump fun t => chi n fun y => f (Fin.cons t y)

/-- The finite sums of functions `c 1_K` with compact convex sets `K`. -/
def Body (n : ℕ) : Submodule ℝ ((Fin n → ℝ) → ℝ) :=
  Submodule.span ℝ {f | ∃ K, IsCompact K ∧ Convex ℝ K ∧ f = ind K}

section Line

lemma drop_eq {g : ℝ → ℝ} {t l : ℝ} (h : ∀ᶠ s in 𝓝[>] t, g s = l) : drop g t = g t - l := by
  have : Tendsto g (𝓝[>] t) (𝓝 l) := tendsto_const_nhds.congr' (h.mono fun _ e => e.symm)
  rw [drop, this.limUnder_eq]

/-- All limits from the right exist, and only finitely many members are not `0`. -/
def Good (g : ℝ → ℝ) : Prop :=
  (∀ t, ∃ l, Tendsto g (𝓝[>] t) (𝓝 l)) ∧ (Function.support (drop g)).Finite

lemma drop_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    drop (f + g) = fun t => drop f t + drop g t := by
  funext t
  obtain ⟨l, hl⟩ := hf.1 t
  obtain ⟨k, hk⟩ := hg.1 t
  rw [drop, drop, drop, hl.limUnder_eq, hk.limUnder_eq,
    show limUnder (𝓝[>] t) (f + g) = l + k from (hl.add hk).limUnder_eq, Pi.add_apply]
  ring

lemma drop_smul {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : drop (c • f) = fun t => c * drop f t := by
  funext t
  obtain ⟨l, hl⟩ := hf.1 t
  rw [drop, drop, hl.limUnder_eq,
    show limUnder (𝓝[>] t) (c • f) = c • l from (hl.const_smul c).limUnder_eq, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  ring

lemma Good.add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : Good (f + g) := by
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hf.1 t
    obtain ⟨k, hk⟩ := hg.1 t
    exact ⟨_, hl.add hk⟩
  · rw [drop_add hf hg]
    exact (hf.2.union hg.2).subset (Function.support_add _ _)

lemma Good.smul {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : Good (c • f) := by
  refine ⟨fun t => ?_, ?_⟩
  · obtain ⟨l, hl⟩ := hf.1 t
    exact ⟨_, hl.const_smul c⟩
  · rw [drop_smul hf c]
    exact hf.2.subset fun t ht h => ht (by change c * drop f t = 0; rw [h, mul_zero])

lemma jump_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) : jump (f + g) = jump f + jump g := by
  rw [jump, drop_add hf hg]
  exact finsum_add_distrib hf.2 hg.2

lemma jump_smul {f : ℝ → ℝ} (hf : Good f) (c : ℝ) : jump (c • f) = c * jump f := by
  rw [jump, drop_smul hf c]
  exact (mul_finsum _ c).symm

/-- If only the member at `p` is not `0`, the sum is this member. -/
lemma jump_single {g : ℝ → ℝ} {p : ℝ} (h : ∀ t ≠ p, drop g t = 0) : jump g = drop g p :=
  finsum_eq_single _ p h

private lemma ind_in {a b s : ℝ} (h : a ≤ s) (k : s ≤ b) : ind (Icc a b) s = 1 := ind_mem ⟨h, k⟩

private lemma ind_out {a b s : ℝ} (h : s < a ∨ b < s) : ind (Icc a b) s = 0 :=
  ind_notMem fun k => h.elim k.1.not_gt k.2.not_gt

/-- For a closed interval the only member different from `0` is `1`, at the right end. -/
lemma drop_Icc {a b : ℝ} (h : a ≤ b) (t : ℝ) : drop (ind (Icc a b)) t = if t = b then 1 else 0 := by
  rcases lt_or_ge t a with p | p
  · rw [drop_eq (l := 0), ind_out (.inl p), sub_self, ite_eq_right (by grind)]
    filter_upwards [Ioo_mem_nhdsGT p] with s hs
    exact ind_out (.inl hs.2)
  rcases lt_or_ge t b with q | q
  · rw [drop_eq (l := 1), ind_in p q.le, sub_self, ite_eq_right q.ne]
    filter_upwards [Ioo_mem_nhdsGT q] with s hs
    exact ind_in (p.trans hs.1.le) hs.2.le
  · have out : ∀ᶠ s in 𝓝[>] t, ind (Icc a b) s = 0 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ind_out (.inr (q.trans_lt hs))
    rw [drop_eq out]
    split_ifs with e
    · rw [e, ind_in h le_rfl, sub_zero]
    · rw [ind_out (.inr (lt_of_le_of_ne q (Ne.symm e))), sub_zero]

lemma good_Icc {a b : ℝ} (h : a ≤ b) : Good (ind (Icc a b)) := by
  refine ⟨fun t => ?_, ?_⟩
  · rcases lt_or_ge t a with p | p
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT p] with s hs
      exact (ind_out (.inl hs.2)).symm
    rcases lt_or_ge t b with q | q
    · refine ⟨1, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsGT q] with s hs
      exact (ind_in (p.trans hs.1.le) hs.2.le).symm
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ind_out (.inr (q.trans_lt hs))).symm
  · refine (finite_singleton b).subset fun t ht => ?_
    by_contra n
    exact ht (by rw [drop_Icc h]; exact ite_eq_right n)

lemma jump_Icc {a b : ℝ} (h : a ≤ b) : jump (ind (Icc a b)) = 1 := by
  rw [jump_single (p := b) fun t ht => by rw [drop_Icc h, ite_eq_right ht], drop_Icc h,
    ite_eq_left rfl]

lemma good_zero : Good 0 := by
  have : drop 0 = 0 := funext fun t => by
    exact (drop_eq (g := 0) (l := 0) (Eventually.of_forall fun _ => rfl)).trans (sub_self 0)
  exact ⟨fun t => ⟨0, tendsto_const_nhds⟩, by simp [this]⟩

/-- For an open interval the only contribution is at the left end. -/
lemma jump_Ioo {a b c : ℝ} (h : a < b) : jump (fun t => if a < t ∧ t < b then c else 0) = -c := by
  have key (t) : drop (fun t => if a < t ∧ t < b then c else 0) t = if t = a then -c else 0 := by
    rcases lt_or_ge t a with p | p
    · rw [drop_eq (l := 0), ite_eq_right (by grind), ite_eq_right p.ne, sub_self]
      filter_upwards [Ioo_mem_nhdsGT p] with s hs
      exact ite_eq_right fun k => k.1.not_gt hs.2
    rcases lt_or_ge t b with q | q
    · rw [drop_eq (l := c)]
      · split_ifs with h1 h2 h2
        · exact (h1.1.ne h2.symm).elim
        · exact sub_self c
        · exact zero_sub c
        · exact (h1 ⟨lt_of_le_of_ne p (Ne.symm h2), q⟩).elim
      · filter_upwards [Ioo_mem_nhdsGT q] with s hs
        exact ite_eq_left ⟨p.trans_lt hs.1, hs.2⟩
    · rw [drop_eq (l := 0), ite_eq_right fun k => q.not_gt k.2, ite_eq_right (h.trans_le q).ne',
        sub_self]
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right fun k => (q.trans_lt hs).not_gt k.2
  rw [jump_single (p := a) fun t ht => by rw [key, ite_eq_right ht], key, ite_eq_left rfl]

/-- A function that is not `0` at one point only. -/
lemma jump_point {p c : ℝ} : jump (fun t => if t = p then c else 0) = c := by
  have key (t) : drop (fun t => if t = p then c else 0) t = if t = p then c else 0 := by
    rw [drop_eq (l := 0), sub_zero]
    rcases lt_or_ge t p with q | q
    · filter_upwards [Ioo_mem_nhdsGT q] with s hs
      exact ite_eq_right hs.2.ne
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ite_eq_right (q.trans_lt hs).ne'
  rw [jump_single (p := p) fun t ht => by rw [key, ite_eq_right ht], key, ite_eq_left rfl]

end Line

/-- The restriction of `f` to the plane `x₁ = t`. -/
def slice {n : ℕ} (t : ℝ) (f : (Fin (n + 1) → ℝ) → ℝ) : (Fin n → ℝ) → ℝ := fun y => f (Fin.cons t y)

lemma slice_ind {n : ℕ} (t : ℝ) (K : Set (Fin (n + 1) → ℝ)) :
    slice t (ind K) = ind {y | (Fin.cons t y : Fin (n + 1) → ℝ) ∈ K} := rfl

lemma section_body {n : ℕ} (t : ℝ) {K : Set (Fin (n + 1) → ℝ)} (hc : IsCompact K)
    (cv : Convex ℝ K) : IsCompact {y : Fin n → ℝ | (Fin.cons t y : Fin (n + 1) → ℝ) ∈ K} ∧
      Convex ℝ {y : Fin n → ℝ | (Fin.cons t y : Fin (n + 1) → ℝ) ∈ K} := by
  constructor
  · have eq : {y : Fin n → ℝ | (Fin.cons t y : Fin (n + 1) → ℝ) ∈ K} =
        Fin.tail '' (K ∩ {x | x 0 = t}) := by
      ext y
      constructor
      · exact fun h => ⟨Fin.cons t y, ⟨h, rfl⟩, Fin.tail_cons _ _⟩
      · rintro ⟨x, ⟨hx, rfl⟩, rfl⟩
        change Fin.cons (x 0) (Fin.tail x) ∈ K
        rwa [Fin.cons_self_tail]
    rw [eq]
    refine (hc.inter_right (isClosed_eq (continuous_apply 0) continuous_const)).image ?_
    exact continuous_pi fun i => continuous_apply i.succ
  · intro x hx y hy s r hs hr one
    have eq : (Fin.cons t (s • x + r • y) : Fin (n + 1) → ℝ) =
        s • (Fin.cons t x : Fin (n + 1) → ℝ) + r • (Fin.cons t y : Fin (n + 1) → ℝ) := by
      refine funext fun i => Fin.cases ?_ (fun j => ?_) i
      · simp [← add_mul, one]
      · simp
    change (Fin.cons t (s • x + r • y) : Fin (n + 1) → ℝ) ∈ K
    rw [eq]
    exact cv hx hy hs hr one

/-- Step 1 (Hadwiger). On the finite sums the function `χ` is linear, and it is `1` for each
nonempty compact convex set. -/
theorem hadwiger (n : ℕ) :
    (∀ f ∈ Body n, ∀ g ∈ Body n, chi n (f + g) = chi n f + chi n g) ∧
    (∀ f ∈ Body n, ∀ c : ℝ, chi n (c • f) = c * chi n f) ∧
    ∀ K : Set (Fin n → ℝ), IsCompact K → Convex ℝ K → K.Nonempty → chi n (ind K) = 1 := by
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun K _ _ ⟨x, hx⟩ => ?_⟩
    exact ind_mem (Subsingleton.elim x 0 ▸ hx)
  | succ n ih =>
    obtain ⟨add, smul, one⟩ := ih
    have zero : chi n 0 = 0 := by simpa using smul 0 (zero_mem _) 0
    -- the restrictions are permitted functions
    have res (t) (f) (hf : f ∈ Body (n + 1)) : slice t f ∈ Body n := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨K, hc, cv, rfl⟩ := hf
        exact Submodule.subset_span ⟨_, (section_body t hc cv).1, (section_body t hc cv).2, rfl⟩
      | zero => exact zero_mem _
      | add f g _ _ hf hg => exact add_mem hf hg
      | smul c f _ hf => exact Submodule.smul_mem _ c hf
    -- for `f = 1_K` the function `g` is `1` on a closed interval and `0` elsewhere
    have body (K : Set (Fin (n + 1) → ℝ)) (hc : IsCompact K) (cv : Convex ℝ K) (ne : K.Nonempty) :
        ∃ a b, a ≤ b ∧ (fun t => chi n (slice t (ind K))) = ind (Icc a b) := by
      let J : Set ℝ := (fun x : Fin (n + 1) → ℝ => x 0) '' K
      have jc : IsCompact J := hc.image (continuous_apply 0)
      have jv : Convex ℝ J := cv.linear_image (LinearMap.proj 0)
      have jn : J.Nonempty := ne.image _
      have eq := eq_Icc_of_connected_compact ⟨jn, jv.isPreconnected⟩ jc
      refine ⟨sInf J, sSup J, ?_, ?_⟩
      · rw [eq] at jn
        exact nonempty_Icc.mp jn
      rw [← eq]
      funext t
      rw [slice_ind]
      by_cases h : t ∈ J
      · obtain ⟨x, hx, rfl⟩ := id h
        rw [ind_mem h]
        refine one _ (section_body _ hc cv).1 (section_body _ hc cv).2 ⟨Fin.tail x, ?_⟩
        change Fin.cons (x 0) (Fin.tail x) ∈ K
        rwa [Fin.cons_self_tail]
      · rw [ind_notMem h, ← zero]
        congr 1
        funext y
        exact ind_notMem fun k => h ⟨_, k, rfl⟩
    -- so `g` is good for all finite sums
    have good (f) (hf : f ∈ Body (n + 1)) : Good fun t => chi n (slice t f) := by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨K, hc, cv, rfl⟩ := hf
        rcases K.eq_empty_or_nonempty with rfl | ne
        · convert good_zero using 1
          funext t
          rw [Pi.zero_apply, ← zero]
          congr 1
          funext y
          exact ind_notMem id
        · obtain ⟨a, b, le, e⟩ := body K hc cv ne
          rw [e]
          exact good_Icc le
      | zero =>
        convert good_zero using 1
        exact funext fun _ => zero
      | add f g hf hg h1 h2 =>
        convert h1.add h2 using 1
        exact funext fun t => add _ (res t f hf) _ (res t g hg)
      | smul c f hf h1 =>
        convert h1.smul c using 1
        exact funext fun t => smul _ (res t f hf) c
    refine ⟨fun f hf g hg => ?_, fun f hf c => ?_, fun K hc cv ne => ?_⟩
    · rw [chi, chi, chi]
      refine Eq.trans (congrArg jump ?_) (jump_add (good f hf) (good g hg))
      exact funext fun t => add _ (res t f hf) _ (res t g hg)
    · rw [chi, chi]
      refine Eq.trans (congrArg jump ?_) (jump_smul (good f hf) c)
      exact funext fun t => smul _ (res t f hf) c
    · obtain ⟨a, b, le, e⟩ := body K hc cv ne
      exact (congrArg jump e).trans (jump_Icc le)

lemma chi_zero (n : ℕ) : chi n 0 = 0 := by simpa using (hadwiger n).2.1 0 (zero_mem _) 0

/-- The measure of a finite sum. -/
lemma chi_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → ℝ)
    (hf : ∀ i ∈ s, f i ∈ Body n) : chi n (∑ i ∈ s, f i) = ∑ i ∈ s, chi n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact chi_zero n
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (hadwiger n).1 _ (hf i (Finset.mem_insert_self i s))
      _ (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

end Arche.Lessons.Polytopes.Hadwiger
