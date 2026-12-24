import Mathlib

open Set Filter Topology
noncomputable section
namespace Arche.Lessons.ContinuousFunctions.Additive

private lemma natural {f : ℝ → ℝ} (h : ∀ x y, f (x+y) = f x + f y)
    (n : ℕ) (x : ℝ) : f (n*x) = n*f x := by
  induction n with
  | zero =>
    have hz : f 0 = 0 := by simpa using h 0 0
    simp [hz]
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, h, ih, add_mul, one_mul]

private lemma rational {f : ℝ → ℝ} (h : ∀ x y, f (x+y) = f x + f y)
    (r : ℚ) (x : ℝ) : f (r*x) = r*f x := by
  have hz : f 0 = 0 := by simpa using h 0 0
  have neg (y : ℝ) : f (-y) = -f y := by
    have H := h y (-y)
    rw [add_neg_cancel, hz] at H
    linarith
  have integer (m : ℤ) : f (m*x) = m*f x := by
    cases m with
    | ofNat n => simpa using natural h n x
    | negSucc n => rw [Int.cast_negSucc, neg_mul, neg, neg_mul, natural h]
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have reduce (y : ℝ) : (r.den : ℝ) * (r*y) = r.num*y := by
    rw [Rat.cast_def]; field_simp
  apply mul_left_cancel₀ hd
  rw [← natural h, reduce, integer, reduce]

def BoundedAboveOnInterval (f : ℝ → ℝ) :=
  ∃ a b M : ℝ, a < b ∧ ∀ x ∈ Icc a b, f x ≤ M

private lemma bound {f : ℝ → ℝ}
    (reg : (∃ x, ContinuousAt f x) ∨ Monotone f ∨ Antitone f ∨ BoundedAboveOnInterval f) :
    BoundedAboveOnInterval f := by
  rcases reg with ⟨x,h⟩ | h | h | h
  · obtain ⟨d,hd,H⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (h (Iio_mem_nhds (show f x < f x + 1 by linarith)))
    rw [Real.closedBall_eq_Icc] at H
    exact ⟨x-d, x+d, f x+1, by linarith, fun _ hy => le_of_lt (H hy)⟩
  · exact ⟨0,1,f 1,one_pos,fun _ hx => h hx.2⟩
  · exact ⟨0,1,f 0,one_pos,fun _ hx => h hx.1⟩
  · exact h

/-- ana.cont.additive.proof. Rational periods propagate the upper bound. -/
theorem linear {f : ℝ → ℝ} (h : ∀ x y, f (x+y) = f x + f y)
    (reg : (∃ x, ContinuousAt f x) ∨ Monotone f ∨ Antitone f ∨ BoundedAboveOnInterval f) :
    ∀ x, f x = f 1 * x := by
  have scale := rational h
  obtain ⟨a,b,M,hab,H⟩ := bound reg
  let g (x : ℝ) := f x - f 1 * x
  have add (x y) : g (x+y) = g x + g y := by unfold g; rw [h]; ring
  have zero (r : ℚ) : g r = 0 := by
    have e := scale r 1
    rw [mul_one] at e
    unfold g; rw [e]; ring
  let B := M + |f 1| * (|a| + |b|)
  have interval (x) (hx : x ∈ Icc a b) : g x ≤ B := by
    have hx' : |x| ≤ |a| + |b| := abs_le.mpr
      ⟨by linarith [neg_le_abs a, hx.1, abs_nonneg b],
       by linarith [le_abs_self b, hx.2, abs_nonneg a]⟩
    have p := mul_le_mul_of_nonneg_left hx' (abs_nonneg (f 1))
    rw [← abs_mul] at p
    unfold g B
    linarith [neg_le_abs (f 1*x), H x hx]
  have globalBound (x : ℝ) : g x ≤ B := by
    obtain ⟨r,l,u⟩ := exists_rat_btwn (sub_lt_sub_right hab x)
    have e := interval (x+r) ⟨by linarith, by linarith⟩
    rwa [add, zero, add_zero] at e
  have nonpos (x : ℝ) : g x ≤ 0 := by
    by_contra! p
    obtain ⟨n,hn⟩ := exists_nat_gt (B / g x)
    exact (not_lt_of_ge ((natural add n x).symm.le.trans (globalBound _)))
      ((div_lt_iff₀ p).mp hn)
  intro x
  have e := add x (-x)
  have z : g 0 = 0 := by simpa using zero 0
  rw [add_neg_cancel, z] at e
  exact sub_eq_zero.mp (show g x = 0 by linarith [nonpos x, nonpos (-x)])

/-- ana.cont.false-additive.witness. The coordinate of one in an extended basis. -/
theorem wild : ∃ f : ℝ → ℝ, (∀ x y, f (x+y) = f x + f y) ∧ f 1 = 1 ∧
    f (Real.sqrt 2) = 0 ∧ (¬ ∃ c : ℝ, ∀ x, f x = c*x) ∧
    DenseRange (fun x => (x, f x)) := by
  classical
  have ne : (1 : ℝ) ≠ Real.sqrt 2 := by
    intro e
    exact irrational_sqrt_two ⟨1, by simpa using e⟩
  have li : LinearIndepOn ℚ id ({1, Real.sqrt 2} : Set ℝ) := by
    rw [linearIndepOn_pair_iff id ne (by simp)]
    intro q e
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using e⟩
  let b := Module.Basis.extend li
  let i : li.extend (subset_univ _) := ⟨1, li.subset_extend _ (by simp)⟩
  let j : li.extend (subset_univ _) := ⟨Real.sqrt 2, li.subset_extend _ (by simp)⟩
  have ij : j ≠ i := fun e => ne (congrArg Subtype.val e.symm)
  let L := b.coord i
  let f (x : ℝ) : ℝ := L x
  have one : L 1 = 1 := by
    rw [← show b i = 1 from Module.Basis.extend_apply_self li i]
    simp [L, Module.Basis.coord_apply]
  have root : L (Real.sqrt 2) = 0 := by
    rw [← show b j = Real.sqrt 2 from Module.Basis.extend_apply_self li j]
    simp [L, Module.Basis.coord_apply, Ne.symm ij]
  have h1 : f 1 = 1 := by simp [f, one]
  have h2 : f (Real.sqrt 2) = 0 := by simp [f, root]
  refine ⟨f, fun x y => by simp [f], h1, h2, ?_, ?_⟩
  · rintro ⟨c,hc⟩
    have e : c = 1 := by simpa [h1] using (hc 1).symm
    have p : 0 < Real.sqrt 2 := by positivity
    apply p.ne; simpa [e, h2] using hc (Real.sqrt 2)
  have graph (r s : ℚ) : f ((r : ℝ) + s * Real.sqrt 2) = r := by
    have e : (r : ℝ) + s * Real.sqrt 2 = r • (1 : ℝ) + s • Real.sqrt 2 := by
      simp [Rat.smul_def]
    rw [e]; unfold f; rw [map_add, map_smul, map_smul, one, root]; simp
  rintro ⟨u,v⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨r,lr,ur⟩ := exists_rat_btwn (show v-ε < v+ε by linarith)
  have p : 0 < Real.sqrt 2 := by positivity
  obtain ⟨s,ls,us⟩ := exists_rat_btwn
    (div_lt_div_of_pos_right (show u-r-ε < u-r+ε by linarith) p)
  refine ⟨_, ⟨(r : ℝ) + s * Real.sqrt 2, rfl⟩, ?_⟩
  simp only [Prod.dist_eq, graph, max_lt_iff, Real.dist_eq, abs_lt]
  constructor <;> constructor <;> linarith [(div_lt_iff₀ p).mp ls, (lt_div_iff₀ p).mp us]

end Arche.Lessons.ContinuousFunctions.Additive
