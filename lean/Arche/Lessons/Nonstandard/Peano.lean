import Arche.Lessons.Contractions.Picard
import Arche.Lessons.Nonstandard.HyperPolygon

/-!
Peano's theorem from a polygon with infinitely many steps: Step 3, the standard part of the polygon
satisfies the equation, and the theorem.
-/

open Filter Topology Set MeasureTheory Metric
open Arche.Lessons.Nonstandard.Shared Arche.Lessons.Nonstandard.Polygons
open Arche.Lessons.Nonstandard.HyperPolygon
open Arche.Lessons.Contractions.Picard (motion)
namespace Arche.Lessons.Nonstandard.Peano
noncomputable section

variable {U : Ultrafilter ℕ} {d : ℕ} {F : ℝ × E d → E d} {a h r M : ℝ} {p : E d} {ν : Hyper U}

section Steps
variable (hU : Free U) (S : Speed F a h p r M) (hν : ν ∈ starNat) (hi : ¬ IsFin ν)
include hU S hν hi

/-- `|F(tₖ, u(tₖ)) - F(tₖ, x(tₖ))|`, extended to `k ∈ *ℕ`. -/
def gap (F : ℝ × E d → E d) (a h : ℝ) (p : E d) (x : ℝ → E d) (n k : ℕ) : ℝ :=
  ‖F (node a h n k, euler F a h p n k) - F (node a h n k, x (node a h n k))‖

/-- Step 3: each difference is infinitesimal, by `τ = st(tₖ)` and the uniform continuity of `F`. -/
lemma gap_small {k : Hyper U} (hk : k ∈ starNat) (hkν : k ≤ ν) :
    Infinitesimal (ext2 (gap F a h p (limit F a h p ν)) ν k) := by
  have large := lt_of_infinite hν hi
  have near := fun {t : ℝ} ht => limit_near hU S hν hi (t := t) ht hk hkν
  have cx := limit_cont hU S hν hi
  have mem := fun {t : ℝ} ht => limit_mem hU S hν hi (t := t) ht
  generalize limit F a h p ν = x at *
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  obtain ⟨k, rfl⟩ := exists_nat_rep hk
  have pos : ∀ᶠ n in (U : Filter ℕ), 0 < v n ∧ k n ≤ v n := ((mk_lt.mp (large 0)).and
    (mk_le.mp hkν)).mono fun n hn => ⟨Nat.cast_pos.mp hn.1, Nat.cast_le.mp hn.2⟩
  have hT : ∀ᶠ n in (U : Filter ℕ), node a h (v n) (k n) ∈ Icc a (a + h) :=
    pos.mono fun n hn => node_mem S.posh.le hn.1 hn.2
  -- `τ = st(tₖ)` is in the interval
  obtain ⟨hf, hτ⟩ := (Calculus.compactness hU _).mp (isCompact_Icc (a := a) (b := a + h))
    (time a h (mk fun n => (v n : ℝ)) (mk fun n => (k n : ℝ))) (mem_star.mpr hT)
  have hn := near_st hf
  -- `u(tₖ) ≈ x(τ)` and `x(τ) ≈ x(tₖ)`
  have h1 := near hτ hn
  rw [polygon_mk] at h1
  have h1' := (pt_near hU (b := fun _ => x _)).mp h1
  have h2 := (Calculus.continuous_iff hU x _ _).mp (cx _ hτ) _ hT (Calculus.near_iff.mp hn)
  -- `F` is uniformly continuous
  have uc := (isCompact_Icc.prod (isCompact_closedBall p r)).uniformContinuousOn_of_continuous S.cont
  have h3 := (Calculus.uniform_iff hU F _).mp uc
    (fun n => (node a h (v n) (k n), euler F a h p (v n) (k n)))
    (fun n => (node a h (v n) (k n), x (node a h (v n) (k n))))
    ((pos.and hT).mono fun n hn => ⟨hn.2, euler_mem S hn.1.1 hn.1.2⟩)
    (hT.mono fun n hn => ⟨hn, mem hn⟩) fun ε he => by
      filter_upwards [h1' (ε / 2) (half_pos he), h2 (ε / 2) (half_pos he)] with n h3 h4
      rw [Prod.dist_eq, dist_self]
      refine max_le he.le ((dist_triangle_right _ _ (x _)).trans ((add_le_add h3 h4).trans_eq ?_))
      exact add_halves ε
  rw [ext2_mk]
  intro ε he
  rw [mk_abs]
  refine mk_le.mpr ((h3 ε he).mono fun n hn => ?_)
  rw [dist_eq_norm] at hn
  rwa [gap, abs_of_nonneg (norm_nonneg _)]

omit S hU hi in
/-- Step 3: the largest of these internally finitely many differences is one of them. -/
lemma largest (g : ℕ → ℕ → ℝ) : ∃ m : ℕ → ℕ, (∀ n, ∀ k ≤ n, g n k ≤ g n (m n)) ∧
    seq (fun n => (m n : ℝ)) ν ∈ starNat ∧ seq (fun n => (m n : ℝ)) ν ≤ ν := by
  choose m hm hg using fun n : ℕ =>
    Finset.exists_max_image (Finset.range (n + 1)) (g n) ⟨0, by simp⟩
  refine ⟨m, fun n k hk => hg n k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), ?_⟩
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  rw [seq_mk]
  exact ⟨mk_nat _, mk_le.mpr (Eventually.of_forall fun n =>
    Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hm (v n)))))⟩

/-- `∑ δ F(tᵢ, x(tᵢ))` over `j ≤ i < k`, the Riemann sum with infinitely many terms. -/
def sums (G : ℝ → E d) (a h : ℝ) (ν j k : Hyper U) : Fin d → Hyper U :=
  fun i => ext3 (fun n j k => riemann G a h n j k i) ν j k

/-- Step 3: `u(tₖ) - u(tⱼ)` differs from the Riemann sum by at most `h` times an infinitesimal. -/
theorem polygon_sums {j k : Hyper U} (hj : j ∈ starNat) (hk : k ∈ starNat) (hjk : j ≤ k) (hkν : k ≤ ν) :
    NearT (polygon F a h p ν k - polygon F a h p ν j)
      (sums (fun t => F (t, limit F a h p ν t)) a h ν j k) := by
  obtain ⟨m, hm, m1, m2⟩ := largest hν (gap F a h p (limit F a h p ν))
  have small := gap_small hU S hν hi m1 m2
  have large := lt_of_infinite hν hi
  generalize limit F a h p ν = x at *
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  obtain ⟨j, rfl⟩ := exists_nat_rep hj
  obtain ⟨k, rfl⟩ := exists_nat_rep hk
  have e : sums (fun t => F (t, x t)) a h (mk fun n => (v n : ℝ)) (mk fun n => (j n : ℝ))
      (mk fun n => (k n : ℝ)) =
      (pt fun n => riemann (fun t => F (t, x t)) a h (v n) (j n) (k n) : Fin d → Hyper U) :=
    funext fun _ => ext3_mk _ _ _ _
  rw [polygon_mk, polygon_mk, pt_sub, e]
  rw [seq_mk, ext2_mk] at small
  refine (pt_near hU).mpr fun ε he => ?_
  have h1 := small (ε / h) (div_pos he S.posh)
  rw [mk_abs] at h1
  filter_upwards [mk_le.mp h1, mk_lt.mp (large 0), mk_le.mp hjk, mk_le.mp hkν] with n h2 pos h3 h4
  have h3 : j n ≤ k n := Nat.cast_le.mp h3
  have h4 : k n ≤ v n := Nat.cast_le.mp h4
  have h0 : 0 < h / v n := div_pos S.posh pos
  rw [dist_eq_norm, euler_sum F a h p _ h3, riemann, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => h / v n * (ε / h)) fun i hi => ?_).trans ?_
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg h0.le]
    exact mul_le_mul_of_nonneg_left ((hm _ i ((Finset.mem_Ico.mp hi).2.le.trans h4)).trans
      ((le_abs_self _).trans h2)) h0.le
  · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have h5 : ((k n - j n : ℕ) : ℝ) ≤ v n := Nat.cast_le.mpr ((Nat.sub_le _ _).trans h4)
    have hh := S.posh
    calc ((k n - j n : ℕ) : ℝ) * (h / v n * (ε / h)) ≤ v n * (h / v n * (ε / h)) := by gcongr
      _ = ε := by field_simp

/-- Step 3: `x(t) - x(s) = ∫ F(τ, x(τ)) dτ` over `[s, t]`. -/
theorem limit_integral {s t : ℝ} (hs : s ∈ Icc a (a + h)) (ht : t ∈ Icc a (a + h)) (hst : s ≤ t) :
    limit F a h p ν t - limit F a h p ν s = ∫ τ in s..t, F (τ, limit F a h p ν τ) := by
  obtain ⟨j1, j2, j3⟩ := place_spec S hν hi hs
  obtain ⟨k1, k2, k3⟩ := place_spec S hν hi ht
  have hj := limit_near hU S hν hi hs j1 j2 j3
  have hk := limit_near hU S hν hi ht k1 k2 k3
  have hjk : place a h ν s ≤ place a h ν t := by
    obtain ⟨v, rfl⟩ := exists_nat_rep hν
    rw [place, place, seq_mk, seq_mk]
    exact mk_le.mpr (Eventually.of_forall fun n => Nat.cast_le.mpr (index_mono S.posh _ hst))
  have h1 := polygon_sums hU S hν hi j1 k1 hjk k2
  -- the Riemann sums have the integral as their standard part
  have cG : ContinuousOn (fun τ => F (τ, limit F a h p ν τ)) (Icc a (a + h)) :=
    S.cont.comp (continuousOn_id.prodMk (limit_cont hU S hν hi))
      fun _ hτ => ⟨hτ, limit_mem hU S hν hi hτ⟩
  have lim := riemann_tendsto S.posh cG hs ht hst
  ext i
  have h2 := (Calculus.limits hU _ _).mp (((EuclideanSpace.proj i).continuous.tendsto _).comp lim) ν hν hi
  have h3 : seq ((EuclideanSpace.proj i : E d →L[ℝ] ℝ) ∘ fun n =>
      riemann (fun τ => F (τ, limit F a h p ν τ)) a h n (index a h n s) (index a h n t)) ν =
      sums (fun τ => F (τ, limit F a h p ν τ)) a h ν (place a h ν s) (place a h ν t) i := by
    generalize limit F a h p ν = x
    obtain ⟨v, rfl⟩ := exists_nat_rep hν
    rw [sums, place, place, seq_mk, seq_mk, seq_mk, ext3_mk]; rfl
  rw [h3] at h2
  -- so do the differences `u(tₖ) - u(tⱼ)`, and also `x(t) - x(s)`
  refine near_real (U := U) (Near.trans ?_ ((h1 i).trans h2))
  have := Infinitesimal.add (hk i).symm (hj i)
  refine Eq.mp (congrArg Infinitesimal ?_) this
  change _ = ((limit F a h p ν t i : Hyper U) - limit F a h p ν s i) - (_ - _)
  simp only [realT]; ring

/-- Step 3: the standard part of the polygon is a solution, for every infinite `ν`. -/
theorem limit_motion : motion a (a + h) p r F (limit F a h p ν) := by
  have le : a ≤ a + h := le_add_of_nonneg_right S.posh.le
  refine (Contractions.Picard.equation le S.cont fun _ ht => limit_mem hU S hν hi ht).mpr
    ⟨limit_cont hU S hν hi, fun t ht => ?_⟩
  rw [← limit_integral hU S hν hi (left_mem_Icc.mpr le) ht ht.1, limit_start hU S hν hi]
  abel
end Steps

/-- `ana.contract.peano.proof-by-infinitesimal-steps`. Peano's theorem in `ℝᵈ` on the interval
`[a, a + min(c, r/M)]`, with the standard part of an internal polygon. -/
theorem peano {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d)} {a c r M : ℝ} (hc : 0 < c) (hr : 0 < r) (hm : 0 < M)
    (cf : ContinuousOn F (Icc a (a + c) ×ˢ closedBall p r))
    (bd : ∀ t ∈ Icc a (a + c), ∀ z ∈ closedBall p r, ‖F (t, z)‖ ≤ M) :
    ∃ x, motion a (a + min c (r / M)) p r F x := by
  have sub : Icc a (a + min c (r / M)) ⊆ Icc a (a + c) :=
    Icc_subset_Icc le_rfl (add_le_add_right (min_le_left _ _) a)
  have S : Speed F a (min c (r / M)) p r M :=
    ⟨lt_min hc (div_pos hr hm), hm, (le_div_iff₀ hm).mp (min_le_right _ _),
      cf.mono (Set.prod_mono sub Subset.rfl), fun t ht => bd t (sub ht)⟩
  obtain ⟨U, hU⟩ := exists_free
  obtain ⟨ν, hν, hi⟩ := exists_infinite hU
  exact ⟨_, limit_motion hU S hν hi⟩

end
end Arche.Lessons.Nonstandard.Peano
