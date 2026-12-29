import Mathlib

/-!
Certificates for claims of the inquiry on continuity (batch Cont3): a square filling curve,
no curve through each point of the square once, no square filling curve with a speed limit,
a function that takes every value everywhere, average distance one half, a square frame,
the cake that two people halve, and commuting functions on an interval.
-/

namespace Arche.Lessons.Claims.Cont3

open Set Function
open scoped unitInterval

/-! ### A square filling curve -/

/-- The closed unit square in the plane. -/
def Q : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- The four maps of the square onto its quarters. -/
noncomputable def A (i : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  if i = 0 then (p.2 / 2, p.1 / 2)
  else if i = 1 then (p.1 / 2, (p.2 + 1) / 2)
  else if i = 2 then ((p.1 + 1) / 2, (p.2 + 1) / 2)
  else (1 - p.2 / 2, (1 - p.1) / 2)

lemma A_cont (i : ℕ) : Continuous (A i) := by
  unfold A
  split_ifs <;> fun_prop

lemma A_mem (i : ℕ) {p : ℝ × ℝ} (hp : p ∈ Q) : A i p ∈ Q := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
  unfold A Q
  split_ifs <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith

lemma A_dist (i : ℕ) (p q : ℝ × ℝ) : dist (A i p) (A i q) = dist p q / 2 := by
  have half : ∀ a b c d : ℝ, a - b = (c - d) / 2 ∨ a - b = -(c - d) / 2 →
      dist a b = dist c d / 2 := by
    rintro a b c d (h | h) <;> simp only [Real.dist_eq, h, abs_div, abs_neg, Nat.abs_ofNat]
  have hmax : ∀ x y : ℝ, max (x / 2) (y / 2) = max x y / 2 := fun x y =>
    max_div_div_right (by norm_num) x y
  have mk : ∀ a b c d : ℝ, dist (a, b) (c, d) = max (dist a c) (dist b d) := fun _ _ _ _ => rfl
  have pq : dist p q = max (dist p.1 q.1) (dist p.2 q.2) := rfl
  have d1 : ∀ x y : ℝ, dist (x / 2) (y / 2) = dist x y / 2 := fun x y =>
    half _ _ _ _ (Or.inl (by ring))
  have d2 : ∀ x y : ℝ, dist ((x + 1) / 2) ((y + 1) / 2) = dist x y / 2 := fun x y =>
    half _ _ _ _ (Or.inl (by ring))
  have d3 : ∀ x y : ℝ, dist (1 - x / 2) (1 - y / 2) = dist x y / 2 := fun x y =>
    half _ _ _ _ (Or.inr (by ring))
  have d4 : ∀ x y : ℝ, dist ((1 - x) / 2) ((1 - y) / 2) = dist x y / 2 := fun x y =>
    half _ _ _ _ (Or.inr (by ring))
  unfold A
  split_ifs <;> rw [mk, pq]
  · rw [d1, d1, hmax, max_comm]
  · rw [d1, d2, hmax]
  · rw [d2, d2, hmax]
  · rw [d3, d4, hmax, max_comm]

noncomputable def cl (x : ℝ) : I := projIcc 0 1 zero_le_one x

lemma cl_cont : Continuous cl := continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))
lemma cl_of_le {x : ℝ} (h : x ≤ 0) : cl x = 0 := projIcc_of_le_left _ h
lemma cl_of_ge {x : ℝ} (h : 1 ≤ x) : cl x = 1 := projIcc_of_right_le _ h
lemma cl_coe (u : I) : cl u = u := projIcc_val _ _

/-- Curves in the square from the lower left to the lower right corner. -/
def X : Set C(I, ℝ × ℝ) := {g | g 0 = (0, 0) ∧ g 1 = (1, 0) ∧ ∀ t, g t ∈ Q}

noncomputable def T (g : C(I, ℝ × ℝ)) : C(I, ℝ × ℝ) where
  toFun t := A 0 (g (cl (4 * t)))
    + (A 1 (g (cl (4 * t - 1))) - A 1 (g 0))
    + (A 2 (g (cl (4 * t - 2))) - A 2 (g 0))
    + (A 3 (g (cl (4 * t - 3))) - A 3 (g 0))
  continuous_toFun := by
    have h : ∀ (i : ℕ) (c : ℝ), Continuous fun t : I => A i (g (cl (4 * t - c))) := fun i c =>
      (A_cont i).comp (g.continuous.comp (cl_cont.comp (by fun_prop)))
    have h0 : Continuous fun t : I => A 0 (g (cl (4 * t))) := by simpa using h 0 0
    exact ((h0.add ((h 1 1).sub continuous_const)).add ((h 2 2).sub continuous_const)).add
      ((h 3 3).sub continuous_const)

lemma T_quarter {g : C(I, ℝ × ℝ)} (hg : g ∈ X) (i : ℕ) (hi : i < 4) (t u : I)
    (ht : (t : ℝ) = (u + i) / 4) : T g t = A i (g u) := by
  obtain ⟨h0, h1, -⟩ := hg
  have j0 : A 0 (g 1) = A 1 (g 0) := by rw [h0, h1]; norm_num [A]
  have j1 : A 1 (g 1) = A 2 (g 0) := by rw [h0, h1]; norm_num [A]
  have j2 : A 2 (g 1) = A 3 (g 0) := by rw [h0, h1]; norm_num [A]
  have hu0 := u.2.1
  have hu1 := u.2.2
  have h4 : (4 : ℝ) * t = u + i := by rw [ht]; ring
  show A 0 (g (cl (4 * t))) + (A 1 (g (cl (4 * t - 1))) - A 1 (g 0))
    + (A 2 (g (cl (4 * t - 2))) - A 2 (g 0)) + (A 3 (g (cl (4 * t - 3))) - A 3 (g 0)) = _
  rw [h4]
  interval_cases i <;> push_cast
  · rw [add_zero, cl_coe, cl_of_le (by linarith : (u : ℝ) - 1 ≤ 0),
      cl_of_le (by linarith : (u : ℝ) - 2 ≤ 0), cl_of_le (by linarith : (u : ℝ) - 3 ≤ 0)]
    abel
  · rw [show (u : ℝ) + 1 - 1 = u by ring, cl_coe, cl_of_ge (by linarith : (1 : ℝ) ≤ u + 1),
      cl_of_le (by linarith : (u : ℝ) + 1 - 2 ≤ 0), cl_of_le (by linarith : (u : ℝ) + 1 - 3 ≤ 0),
      j0]
    abel
  · rw [show (u : ℝ) + 2 - 2 = u by ring, cl_coe, cl_of_ge (by linarith : (1 : ℝ) ≤ u + 2),
      cl_of_ge (by linarith : (1 : ℝ) ≤ u + 2 - 1),
      cl_of_le (by linarith : (u : ℝ) + 2 - 3 ≤ 0), j0, j1]
    abel
  · rw [show (u : ℝ) + 3 - 3 = u by ring, cl_coe, cl_of_ge (by linarith : (1 : ℝ) ≤ u + 3),
      cl_of_ge (by linarith : (1 : ℝ) ≤ u + 3 - 1), cl_of_ge (by linarith : (1 : ℝ) ≤ u + 3 - 2),
      j0, j1, j2]
    abel

lemma split4 (t : I) : ∃ i < 4, ∃ u : I, (t : ℝ) = (u + (i : ℕ)) / 4 := by
  have h0 := t.2.1
  have h1 := t.2.2
  rcases le_total (t : ℝ) (1/4) with a | a
  · exact ⟨0, by norm_num, ⟨4 * t, by linarith, by linarith⟩, by push_cast; simp⟩
  rcases le_total (t : ℝ) (1/2) with b | b
  · exact ⟨1, by norm_num, ⟨4 * t - 1, by linarith, by linarith⟩, by push_cast; simp⟩
  rcases le_total (t : ℝ) (3/4) with c | c
  · exact ⟨2, by norm_num, ⟨4 * t - 2, by linarith, by linarith⟩, by push_cast; simp⟩
  · exact ⟨3, by norm_num, ⟨4 * t - 3, by linarith, by linarith⟩, by push_cast; simp⟩

lemma quarterPt (i : ℕ) (hi : i < 4) (u : I) : ((u : ℝ) + i) / 4 ∈ I := by
  have h0 := u.2.1
  have h1 := u.2.2
  have : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ hi
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  exact ⟨by linarith, by linarith⟩

lemma T_maps : MapsTo T X X := by
  intro g hg
  refine ⟨?_, ?_, ?_⟩
  · rw [T_quarter hg 0 (by norm_num) 0 0 (by simp), hg.1]; norm_num [A]
  · rw [T_quarter hg 3 (by norm_num) 1 1 (by norm_num), hg.2.1]; norm_num [A]
  · intro t
    obtain ⟨i, hi, u, hu⟩ := split4 t
    rw [T_quarter hg i hi t u hu]
    exact A_mem i (hg.2.2 u)

lemma X_closed : IsClosed X := by
  have : X = {g : C(I, ℝ × ℝ) | g 0 = (0, 0)} ∩ {g | g 1 = (1, 0)} ∩ ⋂ t, {g | g t ∈ Q} := by
    ext g; simp [X, and_assoc]
  rw [this]
  refine ((isClosed_eq (continuous_eval_const 0) continuous_const).inter
    (isClosed_eq (continuous_eval_const 1) continuous_const)).inter (isClosed_iInter fun t => ?_)
  exact (isClosed_Icc.prod isClosed_Icc).preimage (continuous_eval_const t)

lemma X_nonempty : X.Nonempty := by
  refine ⟨⟨fun t => ((t : ℝ), 0), by fun_prop⟩, by simp, by simp, fun t => ?_⟩
  exact ⟨t.2, by simp⟩

lemma hilbert_exists : ∃ g ∈ X, T g = g := by
  have : CompleteSpace X := X_closed.completeSpace_coe
  have : Nonempty X := X_nonempty.to_subtype
  have hc : ContractingWith (1/2) (T_maps.restrict T X X) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
    have e : dist (T_maps.restrict T X X f) (T_maps.restrict T X X g) = dist (T f.1) (T g.1) := rfl
    rw [e, ContinuousMap.dist_le (by positivity)]
    intro t
    obtain ⟨i, hi, u, hu⟩ := split4 t
    rw [T_quarter f.2 i hi t u hu, T_quarter g.2 i hi t u hu, A_dist]
    have := ContinuousMap.dist_apply_le_dist (f := f.1) (g := g.1) u
    rw [Subtype.dist_eq]
    push_cast
    linarith
  refine ⟨(hc.fixedPoint (T_maps.restrict T X X)).1, (hc.fixedPoint (T_maps.restrict T X X)).2, ?_⟩
  exact congrArg Subtype.val hc.fixedPoint_isFixedPt

/-- The composition of quarter maps for the `k`-th time interval of stage `n`. -/
noncomputable def B : ℕ → ℕ → ℝ × ℝ → ℝ × ℝ
  | 0, _, p => p
  | n + 1, k, p => B n (k / 4) (A (k % 4) p)

lemma B_dist (n k : ℕ) (p q : ℝ × ℝ) : dist (B n k p) (B n k q) = dist p q / 2 ^ n := by
  induction n generalizing k p q with
  | zero => simp [B]
  | succ n ih => rw [B, B, ih, A_dist, pow_succ]; ring

/-- `v` is a step of length `r` along one of the axes. -/
def Step (r : ℝ) (v : ℝ × ℝ) : Prop := (v.1 = 0 ∧ |v.2| = r) ∨ (|v.1| = r ∧ v.2 = 0)

lemma A_step (i : ℕ) (r : ℝ) (p q : ℝ × ℝ) (h : Step r (q - p)) : Step (r / 2) (A i q - A i p) := by
  have half : ∀ x : ℝ, |x| = r → ∀ y : ℝ, y = x / 2 ∨ y = -x / 2 → |y| = r / 2 := by
    rintro x hx y (rfl | rfl) <;> simp [abs_div, hx]
  unfold Step at h ⊢
  simp only [Prod.fst_sub, Prod.snd_sub] at h ⊢
  unfold A
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> dsimp only <;>
    first
      | exact Or.inl ⟨by linarith, half _ h2 _ (Or.inl (by ring1))⟩
      | exact Or.inl ⟨by linarith, half _ h1 _ (Or.inl (by ring1))⟩
      | exact Or.inl ⟨by linarith, half _ h1 _ (Or.inr (by ring1))⟩
      | exact Or.inr ⟨half _ h2 _ (Or.inl (by ring1)), by linarith⟩
      | exact Or.inr ⟨half _ h2 _ (Or.inr (by ring1)), by linarith⟩
      | exact Or.inr ⟨half _ h1 _ (Or.inl (by ring1)), by linarith⟩

lemma B_step (n k : ℕ) (r : ℝ) (p q : ℝ × ℝ) (h : Step r (q - p)) :
    Step (r / 2 ^ n) (B n k q - B n k p) := by
  induction n generalizing k r p q with
  | zero => simpa [B] using h
  | succ n ih =>
    have := ih (k / 4) (r / 2) _ _ (A_step (k % 4) r p q h)
    rw [B, B, pow_succ']
    rwa [div_div] at this

lemma h_cell {g : C(I, ℝ × ℝ)} (hg : g ∈ X) (hfix : T g = g) (n k : ℕ) (hk : k < 4 ^ n)
    (t u : I) (ht : (t : ℝ) = (u + k) / 4 ^ n) : g t = B n k (g u) := by
  induction n generalizing k t u with
  | zero =>
    have : k = 0 := by simpa using hk
    subst this
    have : t = u := Subtype.ext (by simpa using ht)
    simp [B, this]
  | succ n ih =>
    have hm : k % 4 < 4 := Nat.mod_lt _ (by norm_num)
    have hd : k / 4 < 4 ^ n := by
      rw [pow_succ] at hk; omega
    let w : I := ⟨((u : ℝ) + (k % 4 : ℕ)) / 4, quarterPt _ hm u⟩
    have hw : g w = A (k % 4) (g u) := by
      have := T_quarter hg (k % 4) hm w u rfl
      rwa [hfix] at this
    have htw : (t : ℝ) = (w + (k / 4 : ℕ)) / 4 ^ n := by
      have hk' : (k : ℝ) = 4 * (k / 4 : ℕ) + (k % 4 : ℕ) := by
        exact_mod_cast (Nat.div_add_mod k 4).symm
      rw [ht, pow_succ]
      show _ = (((u : ℝ) + (k % 4 : ℕ)) / 4 + (k / 4 : ℕ)) / 4 ^ n
      conv_lhs => rw [hk']
      field_simp
      ring
    rw [ih (k / 4) hd t w htw, hw, B]

/-- The centre of the square of the `k`-th time interval of stage `n`. -/
noncomputable def mid (n k : ℕ) : ℝ × ℝ := B n k (1/2, 1/2)

lemma cell_junction {g : C(I, ℝ × ℝ)} (hg : g ∈ X) (hfix : T g = g) (n k : ℕ)
    (hk : k + 1 < 4 ^ n) : B n k (1, 0) = B n (k + 1) (0, 0) := by
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have hk1 : ((k : ℝ) + 1) / 4 ^ n ∈ I := by
    refine ⟨by positivity, (div_le_one h4).2 ?_⟩
    exact_mod_cast hk.le
  let t : I := ⟨_, hk1⟩
  have a := h_cell hg hfix n k (by omega) t 1 (by
    show ((k : ℝ) + 1) / 4 ^ n = (((1 : I) : ℝ) + k) / 4 ^ n
    rw [Set.Icc.coe_one, add_comm])
  have b := h_cell hg hfix n (k + 1) hk t 0 (by
    show ((k : ℝ) + 1) / 4 ^ n = (((0 : I) : ℝ) + (k + 1 : ℕ)) / 4 ^ n
    push_cast; simp)
  rw [hg.2.1] at a
  rw [hg.1] at b
  rw [← a, ← b]

/-- `B n k` keeps midpoints. -/
lemma B_mid (n k : ℕ) (p q : ℝ × ℝ) :
    B n k ((1/2 : ℝ) • (p + q)) = (1/2 : ℝ) • (B n k p + B n k q) := by
  induction n generalizing k p q with
  | zero => rfl
  | succ n ih =>
    have : ∀ i, A i ((1/2 : ℝ) • (p + q)) = (1/2 : ℝ) • (A i p + A i q) := by
      intro i
      unfold A
      split_ifs <;> ext <;> simp <;> ring
    rw [B, B, B, this, ih]

lemma mid_step {g : C(I, ℝ × ℝ)} (hg : g ∈ X) (hfix : T g = g) (n : ℕ) :
    ∀ k, k + 1 < 4 ^ n → Step (1 / 2 ^ n) (mid n (k + 1) - mid n k) := by
  induction n with
  | zero => intro k hk; simp at hk
  | succ n ih =>
    intro k hk
    rw [pow_succ] at hk
    have hmid : ∀ j, mid (n + 1) j = B n (j / 4) (A (j % 4) (1/2, 1/2)) := fun j => rfl
    by_cases h3 : k % 4 = 3
    · have e1 : (k + 1) / 4 = k / 4 + 1 := by omega
      have e2 : (k + 1) % 4 = 0 := by omega
      have hq : k / 4 + 1 < 4 ^ n := by omega
      have j := cell_junction hg hfix n (k / 4) hq
      have a3 : A 3 (1/2, 1/2) = (1/2 : ℝ) • ((1, 0) + (1/2, 1/2)) := by
        unfold A; norm_num
      have a0 : A 0 (1/2, 1/2) = (1/2 : ℝ) • ((0, 0) + (1/2, 1/2)) := by
        unfold A; norm_num
      have key : mid (n + 1) (k + 1) - mid (n + 1) k
          = (1/2 : ℝ) • (mid n (k / 4 + 1) - mid n (k / 4)) := by
        rw [hmid, hmid, e1, e2, h3, a3, a0, B_mid, B_mid, j]
        unfold mid
        module
      rw [key]
      have s := ih (k / 4) hq
      have e : (1 : ℝ) / 2 ^ (n + 1) = (1 / 2 ^ n) / 2 := by rw [pow_succ, div_div]
      rw [e]
      unfold Step at s ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases s with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · left
        refine ⟨by rw [s1, mul_zero], ?_⟩
        rw [abs_mul, s2, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; ring
      · right
        refine ⟨?_, by rw [s2, mul_zero]⟩
        rw [abs_mul, s1, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; ring
    · have e1 : (k + 1) / 4 = k / 4 := by omega
      have e2 : (k + 1) % 4 = k % 4 + 1 := by omega
      have hm : k % 4 < 3 := by omega
      rw [hmid, hmid, e1, e2]
      have : Step (1/2) (A (k % 4 + 1) (1/2, 1/2) - A (k % 4) (1/2, 1/2)) := by
        generalize k % 4 = i at hm ⊢
        interval_cases i <;> norm_num [A, Step]
      have := B_step n (k / 4) _ _ _ this
      rwa [div_div, ← pow_succ'] at this

lemma h_surj {g : C(I, ℝ × ℝ)} (hg : g ∈ X) (hfix : T g = g) : Q ⊆ range g := by
  have cover : ∀ p ∈ Q, ∃ i < 4, ∃ q ∈ Q, A i q = p := by
    rintro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
    dsimp only at hx0 hx1 hy0 hy1
    rcases le_total x (1/2) with hx | hx <;> rcases le_total y (1/2) with hy | hy
    · refine ⟨0, by norm_num, (2 * y, 2 * x), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      all_goals first | (dsimp only; linarith) | (norm_num [A])
    · refine ⟨1, by norm_num, (2 * x, 2 * y - 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      all_goals first | (dsimp only; linarith) | (norm_num [A])
    · refine ⟨3, by norm_num, (1 - 2 * y, 2 - 2 * x), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      all_goals first | (dsimp only; linarith) | (refine Prod.ext ?_ ?_ <;> simp [A]; ring)
    · refine ⟨2, by norm_num, (2 * x - 1, 2 * y - 1), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
      all_goals first | (dsimp only; linarith) | (norm_num [A])
  have near : ∀ n : ℕ, ∀ p ∈ Q, ∃ t : I, dist p (g t) ≤ (1/2) ^ n := by
    intro n
    induction n with
    | zero =>
      intro p hp
      refine ⟨0, ?_⟩
      rw [hg.1, pow_zero, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
      simp only [sub_zero]
      exact ⟨abs_le.2 ⟨by linarith [hp.1.1], hp.1.2⟩, abs_le.2 ⟨by linarith [hp.2.1], hp.2.2⟩⟩
    | succ n ih =>
      intro p hp
      obtain ⟨i, hi, q, hq, rfl⟩ := cover p hp
      obtain ⟨t, ht⟩ := ih q hq
      let w : I := ⟨((t : ℝ) + i) / 4, quarterPt _ hi t⟩
      have hw : g w = A i (g t) := by
        have := T_quarter hg i hi w t rfl
        rwa [hfix] at this
      refine ⟨w, ?_⟩
      rw [hw, A_dist, pow_succ]
      linarith
  intro p hp
  have : p ∈ closure (range g) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
    obtain ⟨t, ht⟩ := near n p hp
    exact ⟨g t, mem_range_self t, lt_of_le_of_lt ht hn⟩
  rwa [(isCompact_range g.continuous).isClosed.closure_eq] at this

lemma h_holder {g : C(I, ℝ × ℝ)} (hg : g ∈ X) (hfix : T g = g) (n : ℕ) (s t : I)
    (h : |(s : ℝ) - t| ≤ 1 / 4 ^ n) :
    √(((g s).1 - (g t).1) ^ 2 + ((g s).2 - (g t).2) ^ 2) ≤ √5 / 2 ^ n := by
  wlog hst : (s : ℝ) ≤ t generalizing s t
  · have := this t s (by rwa [abs_sub_comm]) (le_of_not_ge hst)
    rwa [show ((g s).1 - (g t).1) ^ 2 = ((g t).1 - (g s).1) ^ 2 by ring,
      show ((g s).2 - (g t).2) ^ 2 = ((g t).2 - (g s).2) ^ 2 by ring]
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h4n : 0 < 4 ^ n := by positivity
  set N : ℕ := 4 ^ n with hN
  have hNr : (N : ℝ) = 4 ^ n := by rw [hN]; push_cast; rfl
  let c : I → ℕ := fun x => min ⌊(x : ℝ) * 4 ^ n⌋₊ (N - 1)
  have hc : ∀ x : I, c x < N := fun x => by
    have : c x ≤ N - 1 := min_le_right _ _
    omega
  have hcell : ∀ x : I, ∃ u : I, (x : ℝ) = (u + c x) / 4 ^ n := by
    intro x
    have hx0 : (0 : ℝ) ≤ (x : ℝ) * 4 ^ n := mul_nonneg x.2.1 h4.le
    have lo : (c x : ℝ) ≤ (x : ℝ) * 4 ^ n :=
      le_trans (Nat.cast_le.2 (min_le_left _ _)) (Nat.floor_le hx0)
    have hi : (x : ℝ) * 4 ^ n ≤ c x + 1 := by
      rcases le_total ⌊(x : ℝ) * 4 ^ n⌋₊ (N - 1) with m | m
      · have : c x = ⌊(x : ℝ) * 4 ^ n⌋₊ := min_eq_left m
        rw [this]; exact (Nat.lt_floor_add_one _).le
      · have : c x = N - 1 := min_eq_right m
        have e : ((c x : ℕ) : ℝ) + 1 = 4 ^ n := by
          rw [this, ← hNr]; exact_mod_cast Nat.sub_add_cancel h4n
        rw [e]; exact mul_le_of_le_one_left h4.le x.2.2
    refine ⟨⟨(x : ℝ) * 4 ^ n - c x, by linarith, by linarith⟩, ?_⟩
    show (x : ℝ) = ((x : ℝ) * 4 ^ n - c x + c x) / 4 ^ n
    rw [sub_add_cancel, mul_div_cancel_right₀ _ h4.ne']
  have hmono : c s ≤ c t :=
    min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_right hst h4.le)) le_rfl
  have hclose : c t ≤ c s + 1 := by
    have h' : (t : ℝ) * 4 ^ n ≤ s * 4 ^ n + 1 := by
      have := (le_div_iff₀ h4).1 ((abs_le.1 h).1 |> fun a => show (t : ℝ) - s ≤ 1 / 4 ^ n by linarith)
      linarith
    have : ⌊(t : ℝ) * 4 ^ n⌋₊ ≤ ⌊(s : ℝ) * 4 ^ n⌋₊ + 1 := by
      rw [← Nat.floor_add_one (mul_nonneg s.2.1 h4.le)]
      exact Nat.floor_mono h'
    simp only [c]; omega
  have hin : ∀ x : I, dist (g x) (mid n (c x)) ≤ 1 / 2 / 2 ^ n := by
    intro x
    obtain ⟨u, hu⟩ := hcell x
    rw [h_cell hg hfix n (c x) (hc x) x u hu, mid, B_dist]
    apply div_le_div_of_nonneg_right _ (by positivity)
    obtain ⟨⟨a, b⟩, ⟨c', d⟩⟩ := hg.2.2 u
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le]
    dsimp only
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hs := hin s
  have ht := hin t
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hs ht
  set r : ℝ := 1 / 2 ^ n with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : (1 : ℝ) / 2 / 2 ^ n = r / 2 := by rw [hr]; ring
  rw [hr2] at hs ht
  have hr : √5 / 2 ^ n = √(5 * r ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hr0, hr]; ring
  rw [hr]
  apply Real.sqrt_le_sqrt
  obtain ⟨s1, s2⟩ := hs
  obtain ⟨t1, t2⟩ := ht
  rw [abs_le] at s1 s2 t1 t2
  have hm : Step r (mid n (c t) - mid n (c s)) ∨ mid n (c t) = mid n (c s) := by
    rcases eq_or_lt_of_le hmono with e | e
    · right; rw [e]
    · left
      have e' : c t = c s + 1 := by omega
      rw [e']
      exact mid_step hg hfix n (c s) (e' ▸ hc t)
  have sq : ∀ x r : ℝ, -r ≤ x → x ≤ r → x ^ 2 ≤ r ^ 2 := fun x r a b => sq_le_sq' a b
  rcases hm with (⟨m1, m2⟩ | ⟨m1, m2⟩) | m
  · simp only [Prod.fst_sub, Prod.snd_sub] at m1 m2
    obtain ⟨m3, m4⟩ := abs_le.1 m2.le
    have a := sq ((g s).1 - (g t).1) r (by linarith) (by linarith)
    have b := sq ((g s).2 - (g t).2) (2 * r) (by linarith) (by linarith)
    nlinarith
  · simp only [Prod.fst_sub, Prod.snd_sub] at m1 m2
    obtain ⟨m3, m4⟩ := abs_le.1 m1.le
    have a := sq ((g s).1 - (g t).1) (2 * r) (by linarith) (by linarith)
    have b := sq ((g s).2 - (g t).2) r (by linarith) (by linarith)
    nlinarith
  · rw [m] at t1 t2
    have a := sq ((g s).1 - (g t).1) r (by linarith) (by linarith)
    have b := sq ((g s).2 - (g t).2) r (by linarith) (by linarith)
    nlinarith [sq_nonneg r]

/-- `square-curve`. -/
theorem square_curve :
    (∃ h : I → I × I, Continuous h ∧ Surjective h ∧ ∀ (n : ℕ) (s t : I),
      |(s : ℝ) - t| ≤ 1 / 4 ^ n →
        √((((h s).1 : ℝ) - (h t).1) ^ 2 + (((h s).2 : ℝ) - (h t).2) ^ 2) ≤ √5 / 2 ^ n) ∧
    (∀ h : I → I × I, Continuous h → Surjective h →
      (∀ (n : ℕ) (s t : I), |(s : ℝ) - t| ≤ 1 / 4 ^ n →
        √((((h s).1 : ℝ) - (h t).1) ^ 2 + (((h s).2 : ℝ) - (h t).2) ^ 2) ≤ √5 / 2 ^ n) →
      ∀ a : I, ¬ {t : I | (h t).1 = a}.Countable) := by
  constructor
  · obtain ⟨g, hg, hfix⟩ := hilbert_exists
    let h : I → I × I := fun t => (⟨(g t).1, (hg.2.2 t).1⟩, ⟨(g t).2, (hg.2.2 t).2⟩)
    refine ⟨h, ?_, ?_, fun n s t hst => h_holder hg hfix n s t hst⟩
    · exact ((continuous_fst.comp g.continuous).subtype_mk _).prodMk
        ((continuous_snd.comp g.continuous).subtype_mk _)
    · rintro ⟨x, y⟩
      obtain ⟨t, ht⟩ := h_surj hg hfix (show ((x : ℝ), (y : ℝ)) ∈ Q from ⟨x.2, y.2⟩)
      refine ⟨t, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
      · exact congrArg Prod.fst ht
      · exact congrArg Prod.snd ht
  · intro h _ hs _ a hc
    have : (univ : Set I).Countable := by
      refine (hc.image fun t => (h t).2).mono fun y _ => ?_
      obtain ⟨t, ht⟩ := hs (a, y)
      exact ⟨t, by simp [ht], by simp [ht]⟩
    have hI : (Icc (0:ℝ) 1).Countable := by
      have := this.image (Subtype.val : I → ℝ)
      rwa [image_univ, Subtype.range_coe] at this
    exact Cardinal.Real.Icc_countable_iff.not.2 (not_le.2 zero_lt_one) hI

/-! ### No curve through each point exactly once -/

/-- `not-once`. -/
theorem not_once : ¬ ∃ h : I → I × I, Continuous h ∧ Bijective h := by
  rintro ⟨h, hc, hb⟩
  let e : I ≃ₜ I × I := hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hb)
  have he : ∀ x, e x = h x := fun _ => rfl
  let w := h ⟨1/2, by norm_num, by norm_num⟩
  set a := h 0 with ha
  set b := h 1 with hb'
  have hhalf : ∀ p : Path a b, ∃ τ, p τ = w := by
    intro p
    have q : Continuous fun τ => (e.symm (p τ) : ℝ) :=
      continuous_subtypeVal.comp (e.symm.continuous.comp p.continuous)
    have e0 : e.symm (p 0) = 0 := by rw [p.source, ha, ← he, e.symm_apply_apply]
    have e1 : e.symm (p 1) = 1 := by rw [p.target, hb', ← he, e.symm_apply_apply]
    obtain ⟨τ, hτ⟩ := intermediate_value_univ (0 : I) 1 q (show (1/2 : ℝ) ∈ _ by
      simp only [e0, e1]; norm_num)
    refine ⟨τ, ?_⟩
    have : e.symm (p τ) = ⟨1/2, by norm_num, by norm_num⟩ := Subtype.ext hτ
    have := congrArg e this
    rwa [e.apply_symm_apply] at this
  have wa : w ≠ a := fun hw => by
    have := congrArg Subtype.val (hb.1 hw)
    norm_num at this
  have wb : w ≠ b := fun hw => by
    have := congrArg Subtype.val (hb.1 hw)
    norm_num at this
  have ab : a ≠ b := fun hw => by
    have := congrArg Subtype.val (hb.1 hw)
    norm_num at this
  -- straight ways in the square
  have seg : ∀ p q : I × I, ∃ γ : Path p q, ∀ τ,
      ((γ τ).1 : ℝ) = (1 - (τ:ℝ)) * p.1 + τ * q.1 ∧
      ((γ τ).2 : ℝ) = (1 - (τ:ℝ)) * p.2 + τ * q.2 := by
    intro p q
    have mem : ∀ (x y : I) (τ : I), (1 - (τ:ℝ)) * x + τ * y ∈ I := fun x y τ =>
      (convex_Icc (0:ℝ) 1) x.2 y.2 (sub_nonneg.2 τ.2.2) τ.2.1 (sub_add_cancel _ _)
    refine ⟨⟨⟨fun τ => (⟨_, mem p.1 q.1 τ⟩, ⟨_, mem p.2 q.2 τ⟩), by fun_prop⟩, ?_, ?_⟩,
      fun τ => ⟨rfl, rfl⟩⟩
    · ext <;> simp
    · ext <;> simp
  let cr : I × I → ℝ := fun z => ((b.1:ℝ) - a.1) * ((z.2:ℝ) - a.2) - ((b.2:ℝ) - a.2) * ((z.1:ℝ) - a.1)
  have hz : ∃ z : I × I, cr z ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h00 := hcon (0, 0)
    have h10 := hcon (1, 0)
    have h01 := hcon (0, 1)
    simp only [cr, Set.Icc.coe_zero, Set.Icc.coe_one] at h00 h10 h01
    apply ab
    ext
    · linarith
    · linarith
  obtain ⟨z, hz⟩ := hz
  obtain ⟨γ, hγ⟩ := seg a b
  obtain ⟨τ, hτ⟩ := hhalf γ
  -- the parameter of `w` on the straight way
  obtain ⟨l1, l2⟩ := hγ τ
  rw [hτ] at l1 l2
  have wline : cr w = 0 := by simp only [cr, l1, l2]; ring
  obtain ⟨γ1, hγ1⟩ := seg a z
  obtain ⟨γ2, hγ2⟩ := seg z b
  obtain ⟨r, hr⟩ := hhalf (γ1.trans γ2)
  have : w ∈ range γ1 ∨ w ∈ range γ2 := by
    have hmem : w ∈ range (γ1.trans γ2) := ⟨r, hr⟩
    rwa [Path.trans_range] at hmem
  rcases this with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩
  · obtain ⟨m1, m2⟩ := hγ1 ρ
    rw [hρ] at m1 m2
    have : (ρ:ℝ) * cr z = 0 := by
      have : cr w = ρ * cr z := by simp only [cr, m1, m2]; ring
      rw [← this, wline]
    rcases mul_eq_zero.1 this with h0 | h0
    · apply wa
      rw [h0] at m1 m2
      ext
      · rw [m1]; ring
      · rw [m2]; ring
    · exact hz h0
  · obtain ⟨m1, m2⟩ := hγ2 ρ
    rw [hρ] at m1 m2
    have : (1 - (ρ:ℝ)) * cr z = 0 := by
      have : cr w = (1 - (ρ:ℝ)) * cr z := by simp only [cr, m1, m2]; ring
      rw [← this, wline]
    rcases mul_eq_zero.1 this with h0 | h0
    · apply wb
      have h1 : (ρ:ℝ) = 1 := by linarith
      rw [h1] at m1 m2
      ext
      · rw [m1]; ring
      · rw [m2]; ring
    · exact hz h0

/-! ### No speed limit -/

/-- `speed-limit`. -/
theorem speed_limit : ¬ ∃ h : I → I × I, Surjective h ∧ ∃ L : ℝ, ∀ s t : I,
    √((((h s).1 : ℝ) - (h t).1) ^ 2 + (((h s).2 : ℝ) - (h t).2) ^ 2) ≤ L * |(s : ℝ) - t| := by
  rintro ⟨h, hs, L, hL⟩
  let g : ℝ → ℝ × ℝ := fun x => (((h (cl x)).1 : ℝ), ((h (cl x)).2 : ℝ))
  have gl : LipschitzWith (Real.toNNReal L) g := by
    refine LipschitzWith.of_dist_le' fun x y => ?_
    have hcl : |(cl x : ℝ) - cl y| ≤ |x - y| := by
      have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul x y
      simpa [Subtype.dist_eq, Real.dist_eq, cl] using this
    have hL' := hL (cl x) (cl y)
    have hL0 : 0 ≤ L := by
      have := (Real.sqrt_nonneg _).trans (hL 0 1)
      simpa using this
    have le1 : ∀ a b : ℝ, |a| ≤ √(a ^ 2 + b ^ 2) := fun a b =>
      Real.abs_le_sqrt (by nlinarith [sq_nonneg b])
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    refine ⟨((le1 _ _).trans hL').trans (mul_le_mul_of_nonneg_left hcl hL0), ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hcl hL0)
    refine le_trans ?_ hL'
    rw [add_comm]
    exact le1 _ _
  have sub : Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 ⊆ range g := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨t, ht⟩ := hs (⟨x, Ioo_subset_Icc_self hx⟩, ⟨y, Ioo_subset_Icc_self hy⟩)
    refine ⟨t, ?_⟩
    simp only [g, cl_coe, ht]
  have d2 : dimH (range g) = 2 := by
    have : dimH (range g) = Module.finrank ℝ (ℝ × ℝ) := by
      refine Real.dimH_of_nonempty_interior ?_
      refine Set.Nonempty.mono (interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)) ?_
      exact ⟨(1/2, 1/2), by norm_num, by norm_num⟩
    rw [this]; simp
  have d1 := gl.dimH_range_le
  rw [d2, Real.dimH_univ] at d1
  exact absurd d1 (by norm_num)

/-! ### Every value everywhere -/

/-- `wild`. -/
theorem wild :
    (∃ f : Ioo (0:ℝ) 1 → I, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ v : I,
      ∃ x : Ioo (0:ℝ) 1, (x:ℝ) ∈ Ioo a b ∧ f x = v) ∧
    (∀ f : Ioo (0:ℝ) 1 → I, (∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ v : I,
      ∃ x : Ioo (0:ℝ) 1, (x:ℝ) ∈ Ioo a b ∧ f x = v) → ∀ x, ¬ ContinuousAt f x) := by
  constructor
  · let H : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
    have hH : Countable H := by
      have : (H : Set ℝ).Countable := by
        show (range ((Rat.castHom ℝ).toAddMonoidHom)).Countable
        exact countable_range _
      exact this.to_subtype
    have card : Cardinal.mk (ℝ ⧸ H) = Cardinal.continuum := by
      have e := Cardinal.mk_congr (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := H))
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real] at e
      have h1 : Cardinal.mk H ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
      refine le_antisymm ?_ ?_
      · rw [← Cardinal.mk_real]
        exact Cardinal.mk_le_of_surjective QuotientAddGroup.mk_surjective
      · by_contra hlt
        push Not at hlt
        have := Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt
          (h1.trans_lt Cardinal.aleph0_lt_continuum)
        rw [← e] at this
        exact lt_irrefl _ this
    have cardI : Cardinal.mk I = Cardinal.continuum :=
      Cardinal.mk_Icc_real zero_lt_one
    obtain ⟨φ⟩ := Cardinal.eq.1 (card.trans cardI.symm)
    refine ⟨fun x => φ (QuotientAddGroup.mk (x:ℝ)), fun a b ha hab hb v => ?_⟩
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (φ.symm v)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show a - r < b - r by linarith)
    have hx : r + (q:ℝ) ∈ Ioo a b := ⟨by linarith, by linarith⟩
    refine ⟨⟨r + q, lt_of_le_of_lt ha hx.1, lt_of_lt_of_le hx.2 hb⟩, hx, ?_⟩
    have : (QuotientAddGroup.mk (r + (q:ℝ)) : ℝ ⧸ H) = QuotientAddGroup.mk r := by
      rw [QuotientAddGroup.eq]
      exact ⟨-q, by simp⟩
    show φ (QuotientAddGroup.mk (r + (q:ℝ))) = v
    rw [this, hr, φ.apply_symm_apply]
  · intro f hf x hc
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc (1/2) (by norm_num)
    have x0 := x.2.1
    have x1 := x.2.2
    have hab : max 0 ((x:ℝ) - δ) < min 1 ((x:ℝ) + δ) :=
      max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
    have val : ∀ v : I, dist v (f x) < 1/2 := by
      intro v
      obtain ⟨y, hy, rfl⟩ := hf _ _ (le_max_left _ _) hab (min_le_left _ _) v
      apply h
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      have a := (le_max_right (0:ℝ) ((x:ℝ) - δ)).trans_lt hy.1
      have b := hy.2.trans_le (min_le_right (1:ℝ) ((x:ℝ) + δ))
      exact ⟨by linarith, by linarith⟩
    have a := val 0
    have b := val 1
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at a b
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one] at a b
    linarith [a.1, a.2, b.1, b.2]

/-! ### Average distance one half -/

/-- `one-half`. -/
theorem one_half :
    (∀ (n : ℕ), 1 ≤ n → ∀ y : Fin n → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) →
      ∃ x ∈ Icc (0:ℝ) 1, (1 / (n:ℝ)) * ∑ i, |x - y i| = 1/2) ∧
    (∀ c : ℝ, (∀ (n : ℕ), 1 ≤ n → ∀ y : Fin n → ℝ, (∀ i, y i ∈ Icc (0:ℝ) 1) →
      ∃ x ∈ Icc (0:ℝ) 1, (1 / (n:ℝ)) * ∑ i, |x - y i| = c) → c = 1/2) := by
  constructor
  · intro n hn y hy
    set F : ℝ → ℝ := fun x => (1 / (n:ℝ)) * ∑ i, |x - y i| with hF
    have Fc : Continuous F := by rw [hF]; fun_prop
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    have sum : F 0 + F 1 = 1 := by
      have : ∀ i, |0 - y i| + |1 - y i| = 1 := fun i => by
        rw [zero_sub, abs_neg, abs_of_nonneg (hy i).1, abs_of_nonneg (by linarith [(hy i).2])]
        ring
      simp only [hF]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i _ => this i)]
      simp [hn0]
    have : (1/2 : ℝ) ∈ F '' uIcc 0 1 := by
      apply intermediate_value_uIcc Fc.continuousOn
      rcases le_total (F 0) (1/2) with h | h
      · exact mem_uIcc.2 (Or.inl ⟨h, by linarith⟩)
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, h⟩)
    obtain ⟨x, hx, e⟩ := this
    rw [uIcc_of_le zero_le_one] at hx
    exact ⟨x, hx, e⟩
  · intro c hc
    obtain ⟨x, hx, e⟩ := hc 2 (by norm_num) ![0, 1] (fun i => by fin_cases i <;> simp)
    rw [Fin.sum_univ_two] at e
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e
    rw [sub_zero, abs_of_nonneg hx.1, abs_of_nonpos (by linarith [hx.2])] at e
    rw [← e]; push_cast; ring

/-! ### A square frame -/

/-- `square-frame`. -/
theorem square_frame (K : Set (ℝ × ℝ)) (hK : IsCompact K) (_hconv : Convex ℝ K)
    (hnt : K.Nontrivial) :
    ∃ θ α β s : ℝ, 0 < s ∧
      (let U : ℝ × ℝ → ℝ := fun p => p.1 * Real.cos θ + p.2 * Real.sin θ;
       let V : ℝ × ℝ → ℝ := fun p => -p.1 * Real.sin θ + p.2 * Real.cos θ;
       (∀ p ∈ K, U p ∈ Icc α (α + s) ∧ V p ∈ Icc β (β + s)) ∧
       (∃ p ∈ K, U p = α) ∧ (∃ p ∈ K, U p = α + s) ∧
       (∃ p ∈ K, V p = β) ∧ (∃ p ∈ K, V p = β + s)) := by
  let d : ℝ → ℝ × ℝ → ℝ := fun θ p => p.1 * Real.cos θ + p.2 * Real.sin θ
  let h : ℝ → ℝ := fun θ => sSup (d θ '' K)
  have hcont : Continuous h := by
    apply hK.continuous_sSup
    show Continuous fun q : ℝ × (ℝ × ℝ) => q.2.1 * Real.cos q.1 + q.2.2 * Real.sin q.1
    fun_prop
  have ne := hnt.nonempty
  have dc : ∀ θ, ContinuousOn (d θ) K := fun θ => by
    apply Continuous.continuousOn; simp only [d]; fun_prop
  have att : ∀ θ, ∃ p ∈ K, d θ p = h θ ∧ ∀ q ∈ K, d θ q ≤ h θ := by
    intro θ
    obtain ⟨p, hp, e, m⟩ := hK.exists_sSup_image_eq_and_ge ne (dc θ)
    exact ⟨p, hp, e.symm, fun q hq => (m q hq).trans_eq e.symm⟩
  have dpi : ∀ θ p, d (θ + Real.pi) p = -d θ p := fun θ p => by
    simp only [d, Real.cos_add_pi, Real.sin_add_pi]; ring
  have per : ∀ θ, h (θ + 2 * Real.pi) = h θ := fun θ => by
    have : d (θ + 2 * Real.pi) = d θ := by
      funext p; simp only [d, Real.cos_add_two_pi, Real.sin_add_two_pi]
    simp only [h, this]
  let w : ℝ → ℝ := fun θ => h θ + h (θ + Real.pi)
  have wper : ∀ θ, w (θ + Real.pi) = w θ := fun θ => by
    simp only [w]
    rw [add_assoc, ← two_mul, per, add_comm]
  let D : ℝ → ℝ := fun θ => w θ - w (θ + Real.pi / 2)
  have Dc : Continuous D := by
    have wc : Continuous w := hcont.add (hcont.comp (by fun_prop))
    exact wc.sub (wc.comp (by fun_prop))
  have Danti : D (Real.pi / 2) = - D 0 := by
    have : w (Real.pi / 2 + Real.pi / 2) = w 0 := by
      rw [add_halves, ← wper 0, zero_add]
    simp only [D, zero_add, this]; ring
  have : (0:ℝ) ∈ D '' uIcc 0 (Real.pi / 2) := by
    apply intermediate_value_uIcc Dc.continuousOn
    rw [Danti]
    rcases le_total (D 0) 0 with a | a
    · exact mem_uIcc.2 (Or.inl ⟨a, by linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, a⟩)
  obtain ⟨θ, -, hθ⟩ := this
  have eqw : w (θ + Real.pi / 2) = w θ := by
    simp only [D] at hθ; linarith
  obtain ⟨p1, hp1, e1, m1⟩ := att θ
  obtain ⟨p2, hp2, e2, m2⟩ := att (θ + Real.pi)
  obtain ⟨p3, hp3, e3, m3⟩ := att (θ + Real.pi / 2)
  obtain ⟨p4, hp4, e4, m4⟩ := att (θ + Real.pi / 2 + Real.pi)
  have dV : ∀ p : ℝ × ℝ, d (θ + Real.pi / 2) p = -p.1 * Real.sin θ + p.2 * Real.cos θ := fun p => by
    simp only [d, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]; ring
  have bU : ∀ p ∈ K, d θ p ∈ Icc (-h (θ + Real.pi)) (-h (θ + Real.pi) + w θ) := by
    intro p hp
    have a := m1 p hp
    have b := m2 p hp
    rw [dpi] at b
    refine ⟨by linarith, ?_⟩
    simp only [w]; linarith
  have bV : ∀ p ∈ K, d (θ + Real.pi / 2) p ∈
      Icc (-h (θ + Real.pi / 2 + Real.pi)) (-h (θ + Real.pi / 2 + Real.pi) + w θ) := by
    intro p hp
    have a := m3 p hp
    have b := m4 p hp
    rw [dpi] at b
    refine ⟨by linarith, ?_⟩
    rw [← eqw]; simp only [w]; linarith
  have spos : 0 < w θ := by
    obtain ⟨p, hp, q, hq, hne⟩ := hnt
    have a := bU p hp
    have b := bU q hq
    have c := bV p hp
    have e := bV q hq
    by_contra hcon
    push Not at hcon
    have u : d θ p = d θ q := by
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      linarith
    have v : d (θ + Real.pi / 2) p = d (θ + Real.pi / 2) q := by
      obtain ⟨c1, c2⟩ := c
      obtain ⟨e1', e2'⟩ := e
      linarith
    rw [dV, dV] at v
    simp only [d] at u
    have cs := Real.sin_sq_add_cos_sq θ
    apply hne
    ext
    · linear_combination Real.cos θ * u - Real.sin θ * v - (p.1 - q.1) * cs
    · linear_combination Real.sin θ * u + Real.cos θ * v - (p.2 - q.2) * cs
  refine ⟨θ, -h (θ + Real.pi), -h (θ + Real.pi / 2 + Real.pi), w θ, spos, ?_⟩
  intro U V
  have hU : ∀ p, U p = d θ p := fun p => rfl
  have hV : ∀ p, V p = d (θ + Real.pi / 2) p := fun p => (dV p).symm
  refine ⟨fun p hp => ?_, ⟨p2, hp2, ?_⟩, ⟨p1, hp1, ?_⟩, ⟨p4, hp4, ?_⟩, ⟨p3, hp3, ?_⟩⟩
  · rw [hU, hV]; exact ⟨bU p hp, bV p hp⟩
  · rw [dpi] at e2; rw [hU]; linarith
  · rw [hU, e1]; simp only [w]; ring
  · rw [dpi] at e4; rw [hV]; linarith
  · rw [hV, e3, ← eqw]; simp only [w]; ring

/-! ### Both agree -/

/-- `both-agree`. -/
theorem both_agree (u v : I → I) (hu : Continuous u) (hv : Continuous v)
    (um : StrictMono u) (_vm : StrictMono v) (u0 : u 0 = 0) (v0 : v 0 = 0)
    (u1 : u 1 = 1) (v1 : v 1 = 1) :
    ∃ x y : I, x ≤ y ∧ (u y : ℝ) - u x = 1/2 ∧ (v y : ℝ) - v x = 1/2 := by
  have us : Surjective u := by
    intro z
    have := intermediate_value_univ (0 : I) 1 hu
    exact this ⟨by rw [u0]; exact z.2.1, by rw [u1]; exact z.2.2⟩
  let e : I ≃o I := um.orderIsoOfSurjective u us
  have ue : ∀ z, u (e.symm z) = z := fun z => e.apply_symm_apply z
  have eu : ∀ x, e.symm (u x) = x := fun x => e.symm_apply_apply x
  let half : I := ⟨1/2, by norm_num, by norm_num⟩
  let m : I := e.symm half
  have um' : u m = half := ue half
  let y : I → I := fun x => e.symm (cl ((u x : ℝ) + 1/2))
  have yc : Continuous y :=
    e.symm.toHomeomorph.continuous.comp (cl_cont.comp ((continuous_subtypeVal.comp hu).add
      continuous_const))
  have uy : ∀ x ≤ m, (u (y x) : ℝ) = u x + 1/2 := by
    intro x hx
    have h1 : (u x : ℝ) ≤ 1/2 := by
      have := um.monotone hx
      rw [um'] at this; exact this
    have : (u x : ℝ) + 1/2 ∈ I := ⟨by linarith [(u x).2.1], by linarith⟩
    have c : cl ((u x : ℝ) + 1/2) = ⟨_, this⟩ := projIcc_of_mem _ this
    simp only [y, ue, c]
  let D : I → ℝ := fun x => (v (y x) : ℝ) - v x - 1/2
  have Dc : Continuous D :=
    ((continuous_subtypeVal.comp (hv.comp yc)).sub (continuous_subtypeVal.comp hv)).sub
      continuous_const
  have y0 : y 0 = m := by
    have : (u (y 0) : ℝ) = u m := by
      have h0m : (0:I) ≤ m := m.2.1
      rw [uy 0 h0m, u0, um']; simp [half]
    exact um.injective (Subtype.ext this)
  have ym : y m = 1 := by
    have : (u (y m) : ℝ) = u 1 := by
      rw [uy m le_rfl, um', u1]; norm_num [half]
    exact um.injective (Subtype.ext this)
  have D0 : D 0 = (v m : ℝ) - 1/2 := by simp [D, y0, v0]
  have Dm : D m = -((v m : ℝ) - 1/2) := by simp only [D, ym, v1, Set.Icc.coe_one]; ring
  have : (0:ℝ) ∈ D '' uIcc 0 m := by
    apply intermediate_value_uIcc Dc.continuousOn
    rw [D0, Dm]
    rcases le_total ((v m : ℝ) - 1/2) 0 with a | a
    · exact mem_uIcc.2 (Or.inl ⟨a, by linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, a⟩)
  obtain ⟨x, hx, hD⟩ := this
  rw [uIcc_of_le (show (0:I) ≤ m from m.2.1)] at hx
  have h1 := uy x hx.2
  refine ⟨x, y x, ?_, by linarith, by simp only [D] at hD; linarith⟩
  have : u x ≤ u (y x) := Subtype.coe_le_coe.1 (by linarith)
  exact um.le_iff_le.1 this

/-! ### Commuting functions -/

/-- `commuting`. -/
theorem commuting (f g : I → I) (hf : Continuous f) (hg : Continuous g)
    (hc : f ∘ g = g ∘ f) : ∃ x, f x = g x := by
  by_contra hne
  push Not at hne
  have fr : Continuous fun x => (f x : ℝ) := continuous_subtypeVal.comp hf
  have gr : Continuous fun x => (g x : ℝ) := continuous_subtypeVal.comp hg
  let S : Set I := {x | g x = x}
  have Sne : S.Nonempty := by
    let D : I → ℝ := fun x => (g x : ℝ) - x
    have Dc : Continuous D := gr.sub continuous_subtypeVal
    obtain ⟨x, hx⟩ := intermediate_value_univ (1 : I) 0 Dc (show (0:ℝ) ∈ _ from
      ⟨by simp only [D, Set.Icc.coe_one]; linarith [(g 1).2.2],
       by simp only [D, Set.Icc.coe_zero]; linarith [(g 0).2.1]⟩)
    exact ⟨x, Subtype.ext (by simp only [D] at hx; linarith)⟩
  have Sc : IsCompact S := (isClosed_eq hg continuous_id).isCompact
  have fix : ∀ x ∈ S, f x ∈ S := fun x hx => by
    have := congrFun hc x
    simp only [comp_apply] at this
    show g (f x) = f x
    rw [← this, hx]
  -- the sign of `f - g` is constant
  have sign : (∀ x, g x < f x) ∨ (∀ x, f x < g x) := by
    by_contra h
    push Not at h
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
    let D : I → ℝ := fun x => (f x : ℝ) - g x
    have Dc : Continuous D := fr.sub gr
    obtain ⟨x, hx⟩ := intermediate_value_univ a b Dc (show (0:ℝ) ∈ _ from
      ⟨by simp only [D]; linarith [Subtype.coe_le_coe.2 ha],
       by simp only [D]; linarith [Subtype.coe_le_coe.2 hb]⟩)
    exact hne x (Subtype.ext (by simp only [D] at hx; linarith))
  rcases sign with s | s
  · obtain ⟨p, hp⟩ := Sc.exists_isGreatest Sne
    have h1 : g p = p := hp.1
    have h2 := s p
    rw [h1] at h2
    exact absurd (hp.2 (fix p hp.1)) (not_le.2 h2)
  · obtain ⟨p, hp⟩ := Sc.exists_isLeast Sne
    have h1 : g p = p := hp.1
    have h2 := s p
    rw [h1] at h2
    exact absurd (hp.2 (fix p hp.1)) (not_le.2 h2)

end Arche.Lessons.Claims.Cont3
