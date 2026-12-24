import Arche.Lessons.Nonstandard.Calculus
import Arche.Lessons.Nonstandard.Polygons
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Steps 1 and 2 of Peano's theorem from a polygon with infinitely many steps. The polygon `u` is the extension of the
function `(n, k) ↦ uⁿ(tₖ)` at an infinite `n = ν`, a function on the `k ≤ ν` in `*ℕ` with values in
`(*ℝ)ᵈ`; its standard part is a continuous function.
-/

open Filter Topology Set MeasureTheory Metric
open Arche.Lessons.Nonstandard.Shared Arche.Lessons.Nonstandard.Polygons
namespace Arche.Lessons.Nonstandard.HyperPolygon
noncomputable section

variable {U : Ultrafilter ℕ} {d : ℕ}

abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### Points of `(*ℝ)ᵈ` and extensions of functions of natural numbers -/

/-- The extension of `g : ℕ² → ℝ` to `*ℕ²`. -/
def ext2 (g : ℕ → ℕ → ℝ) (x y : Hyper U) : Hyper U :=
  fnT (fun v : Fin 2 → ℝ => g ⌊v 0⌋₊ ⌊v 1⌋₊) ![x, y]

/-- The extension of `g : ℕ³ → ℝ` to `*ℕ³`. -/
def ext3 (g : ℕ → ℕ → ℕ → ℝ) (x y z : Hyper U) : Hyper U :=
  fnT (fun v : Fin 3 → ℝ => g ⌊v 0⌋₊ ⌊v 1⌋₊ ⌊v 2⌋₊) ![x, y, z]

lemma ext2_mk (g : ℕ → ℕ → ℝ) (a b : ℕ → ℕ) :
    ext2 g (mk fun n => (a n : ℝ)) (mk fun n => (b n : ℝ)) = (mk fun n => g (a n) (b n) : Hyper U) := by
  have e : (![mk fun n => (a n : ℝ), mk fun n => (b n : ℝ)] : Fin 2 → Hyper U) =
      tuple ![fun n => (a n : ℝ), fun n => (b n : ℝ)] := by funext i; fin_cases i <;> rfl
  rw [ext2, e, fnT_tuple]; simp

lemma ext3_mk (g : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ → ℕ) :
    ext3 g (mk fun n => (a n : ℝ)) (mk fun n => (b n : ℝ)) (mk fun n => (c n : ℝ)) =
      (mk fun n => g (a n) (b n) (c n) : Hyper U) := by
  have e : (![mk fun n => (a n : ℝ), mk fun n => (b n : ℝ), mk fun n => (c n : ℝ)] :
      Fin 3 → Hyper U) = tuple ![fun n => (a n : ℝ), fun n => (b n : ℝ), fun n => (c n : ℝ)] := by
    funext i; fin_cases i <;> rfl
  rw [ext3, e, fnT_tuple]; simp

/-- The point `[aₙ]` of `(*ℝ)ᵈ`. -/
def pt (a : ℕ → E d) : Fin d → Hyper U := tuple fun i n => a n i

/-- The extension of the norm to `(*ℝ)ᵈ`. -/
def hnorm (x : Fin d → Hyper U) : Hyper U := fnT (fun v => ‖WithLp.toLp 2 v‖) x

lemma hnorm_pt (a : ℕ → E d) : hnorm (pt a : Fin d → Hyper U) = mk fun n => ‖a n‖ :=
  fnT_tuple _ _

lemma pt_sub (a b : ℕ → E d) : (pt a - pt b : Fin d → Hyper U) = pt fun n => a n - b n := rfl

/-- `x ≈ y` in each coordinate means that the distances are infinitesimal. -/
lemma pt_near (hU : Free U) {a b : ℕ → E d} :
    NearT (pt a : Fin d → Hyper U) (pt b) ↔ Calculus.Close U a b := by
  have c1 : UniformContinuousOn (WithLp.ofLp : E d → Fin d → ℝ) univ :=
    (PiLp.uniformContinuous_ofLp 2 _).uniformContinuousOn
  have c2 : UniformContinuousOn (WithLp.toLp 2 : (Fin d → ℝ) → E d) univ :=
    (PiLp.uniformContinuous_toLp 2 _).uniformContinuousOn
  refine Calculus.nearT_iff.trans ⟨fun h => ?_, fun h => ?_⟩
  · exact (Calculus.uniform_iff hU _ _).mp c2 _ _ (by simp) (by simp) h
  · exact (Calculus.uniform_iff hU _ _).mp c1 _ _ (by simp) (by simp) h

/-- The extension of a set of points. -/
def hball (p : E d) (r : ℝ) : Set (Fin d → Hyper U) :=
  starT (WithLp.toLp 2 ⁻¹' closedBall p r)

/-! ### Step 1: the polygon -/

variable {F : ℝ × E d → E d} {a h r M : ℝ} {p : E d} {ν : Hyper U}

/-- `tₖ = a + k h/ν` for `k ∈ *ℕ`. -/
def time (a h : ℝ) (ν k : Hyper U) : Hyper U := a + k * (h / ν)

/-- `u(tₖ)`: the extension of `(n, k) ↦ uⁿ(tₖ)` at `n = ν`. -/
def polygon (F : ℝ × E d → E d) (a h : ℝ) (p : E d) (ν k : Hyper U) : Fin d → Hyper U :=
  fun i => ext2 (fun n k => euler F a h p n k i) ν k

/-- `∑ δ F(tᵢ, u(tᵢ))` over `j ≤ i < k`, coordinate by coordinate. -/
def slopes (F : ℝ × E d → E d) (a h : ℝ) (p : E d) (ν j k : Hyper U) : Fin d → Hyper U :=
  fun l => ext3 (fun n j k =>
    ∑ i ∈ Finset.Ico j k, h / n * F (node a h n i, euler F a h p n i) l) ν j k

lemma time_mk (v k : ℕ → ℕ) : time a h (mk fun n => (v n : ℝ)) (mk fun n => (k n : ℝ)) =
    (mk fun n => node a h (v n) (k n) : Hyper U) := rfl

lemma polygon_mk (v k : ℕ → ℕ) :
    polygon F a h p (mk fun n => (v n : ℝ)) (mk fun n => (k n : ℝ)) =
      (pt fun n => euler F a h p (v n) (k n) : Fin d → Hyper U) := funext fun _ => ext2_mk _ _ _

/-- Step 1: the step is infinitesimal, the polygon has values in `*B`, and the two formulas hold. -/
theorem step1 (S : Speed F a h p r M) (hν : ν ∈ starNat) (hi : ¬ IsFin ν) :
    Infinitesimal ((h : Hyper U) / ν) ∧ ∀ j ∈ starNat, ∀ k ∈ starNat, j ≤ k → k ≤ ν →
      polygon F a h p ν k ∈ hball p r ∧
      hnorm (polygon F a h p ν k - polygon F a h p ν j) ≤ M * |time a h ν k - time a h ν j| ∧
      polygon F a h p ν k - polygon F a h p ν j = slopes F a h p ν j k := by
  have large := lt_of_infinite hν hi
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  have pos : ∀ᶠ n in (U : Filter ℕ), 0 < v n := (mk_lt.mp (large 0)).mono fun n => Nat.cast_pos.mp
  refine ⟨?_, fun j hj k hk hjk hkν => ?_⟩
  · refine fun ε he => (mk_abs fun n => h / v n).trans_le (mk_le.mpr ?_)
    filter_upwards [pos, mk_lt.mp (large (h / ε))] with n hn h1
    rw [abs_of_pos (div_pos S.posh (Nat.cast_pos.mpr hn)), div_le_iff₀ (Nat.cast_pos.mpr hn)]
    rw [div_lt_iff₀ he] at h1; linarith
  · obtain ⟨j, rfl⟩ := exists_nat_rep hj
    obtain ⟨k, rfl⟩ := exists_nat_rep hk
    have le : ∀ᶠ n in (U : Filter ℕ), j n ≤ k n ∧ k n ≤ v n :=
      ((mk_le.mp hjk).and (mk_le.mp hkν)).mono fun n hn => ⟨Nat.cast_le.mp hn.1, Nat.cast_le.mp hn.2⟩
    rw [polygon_mk, polygon_mk, pt_sub, hnorm_pt]
    refine ⟨mem_starT.mpr ?_, ?_, funext fun l => ?_⟩
    · filter_upwards [pos, le] with n hn hle
      exact euler_mem S hn hle.2
    · refine mk_le.mpr ?_
      filter_upwards [pos, le] with n hn hle
      exact euler_lip S hn hle.1 hle.2
    · refine Eq.trans (mk_eq.mpr ?_) (ext3_mk _ _ _ _).symm
      filter_upwards [le] with n hle
      have := congrArg (fun z : E d => z l) (euler_sum F a h p (v n) hle.1)
      simpa using this

/-! ### Step 2: the standard part -/

/-- The largest `k ∈ *ℕ` with `tₖ ≤ t`. -/
def place (a h : ℝ) (ν : Hyper U) (t : ℝ) : Hyper U := seq (fun n => (index a h n t : ℝ)) ν

/-- `x(t) = st(u(tₖ))` with a `tₖ ≈ t`. -/
def limit (F : ℝ × E d → E d) (a h : ℝ) (p : E d) (ν : Hyper U) (t : ℝ) : E d :=
  WithLp.toLp 2 (stT (polygon F a h p ν (place a h ν t)))

section Steps
variable (hU : Free U) (S : Speed F a h p r M) (hν : ν ∈ starNat) (hi : ¬ IsFin ν)
include S hν hi

lemma place_spec {t : ℝ} (ht : t ∈ Icc a (a + h)) : place a h ν t ∈ starNat ∧ place a h ν t ≤ ν ∧
    Near (time a h ν (place a h ν t)) t := by
  have small := (step1 S hν hi).1
  have large := lt_of_infinite hν hi
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  have pos : ∀ᶠ n in (U : Filter ℕ), 0 < v n := (mk_lt.mp (large 0)).mono fun n => Nat.cast_pos.mp
  rw [place, seq_mk]
  refine ⟨mk_nat _, mk_le.mpr (pos.mono fun n hn => Nat.cast_le.mpr (index_spec S.posh hn ht).1), ?_⟩
  refine small.of_abs_le ?_
  rw [time_mk]
  refine (mk_abs fun n => node a h (v n) (index a h (v n) t) - t).trans_le
    ((mk_le.mpr ?_).trans_eq (mk_abs fun n => h / v n).symm)
  filter_upwards [pos] with n hn
  obtain ⟨-, h1, h2⟩ := index_spec S.posh hn ht
  rw [abs_of_nonpos (by linarith), abs_of_pos (div_pos S.posh (Nat.cast_pos.mpr hn))]; linarith

/-- The first formula without the condition `j ≤ k`. -/
lemma polygon_lip {j k : Hyper U} (hj : j ∈ starNat) (hk : k ∈ starNat) (hjν : j ≤ ν) (hkν : k ≤ ν) :
    hnorm (polygon F a h p ν k - polygon F a h p ν j) ≤ M * |time a h ν k - time a h ν j| := by
  rcases le_total j k with hjk | hjk
  · exact ((step1 S hν hi).2 j hj k hk hjk hkν).2.1
  · have := ((step1 S hν hi).2 k hk j hj hjk hjν).2.1
    obtain ⟨v, rfl⟩ := exists_nat_rep hν
    obtain ⟨j, rfl⟩ := exists_nat_rep hj
    obtain ⟨k, rfl⟩ := exists_nat_rep hk
    rw [polygon_mk, polygon_mk, pt_sub, hnorm_pt] at this ⊢
    rw [abs_sub_comm]
    simpa only [norm_sub_rev] using this

include hU
/-- Infinitely near points of time have infinitely near points of the polygon. -/
lemma polygon_near {j k : Hyper U} (hj : j ∈ starNat) (hk : k ∈ starNat) (hjν : j ≤ ν) (hkν : k ≤ ν)
    (hn : Near (time a h ν k) (time a h ν j)) :
    NearT (polygon F a h p ν k) (polygon F a h p ν j) := by
  have h1 := polygon_lip S hν hi hj hk hjν hkν
  have h2 : Infinitesimal (hnorm (polygon F a h p ν k - polygon F a h p ν j)) := by
    refine (hn.mul_fin (isFin_real M)).of_abs_le ?_
    have pM : (0 : Hyper U) ≤ (M : Hyper U) := real_le.mpr S.posM.le
    refine (abs_of_nonneg ?_).trans_le (h1.trans_eq ?_)
    · obtain ⟨c, hc⟩ := exists_tuple (polygon F a h p ν k - polygon F a h p ν j)
      rw [hc, hnorm, fnT_tuple]
      exact mk_le.mpr (Eventually.of_forall fun n => norm_nonneg _)
    · rw [abs_mul, abs_of_nonneg pM, mul_comm]
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  obtain ⟨j, rfl⟩ := exists_nat_rep hj
  obtain ⟨k, rfl⟩ := exists_nat_rep hk
  rw [polygon_mk, polygon_mk] at h2 ⊢
  rw [pt_sub, hnorm_pt] at h2
  refine (pt_near hU).mpr fun ε he => ?_
  have h3 := h2 ε he
  rw [mk_abs] at h3
  refine (mk_le.mp h3).mono fun n hn => ?_
  rw [dist_eq_norm]; simpa using hn

/-- Step 2: the standard part of a point of the polygon exists and is in `B`, as `B` is compact. -/
lemma polygon_st {k : Hyper U} (hk : k ∈ starNat) (hkν : k ≤ ν) :
    IsFinT (polygon F a h p ν k) ∧ WithLp.toLp 2 (stT (polygon F a h p ν k)) ∈ closedBall p r := by
  have hK : IsCompact (WithLp.toLp 2 ⁻¹' closedBall p r : Set (Fin d → ℝ)) :=
    (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).symm.isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall p r)
  exact (Calculus.compactnessT hU _).mp hK _ ((step1 S hν hi).2 k hk k hk le_rfl hkν).1

/-- Step 2: `x(t)` does not depend on the choice of `tₖ ≈ t`. -/
theorem limit_near {t : ℝ} (ht : t ∈ Icc a (a + h)) {k : Hyper U} (hk : k ∈ starNat) (hkν : k ≤ ν)
    (hn : Near (time a h ν k) t) : NearT (polygon F a h p ν k) (realT (limit F a h p ν t).ofLp) := by
  obtain ⟨h1, h2, h3⟩ := place_spec S hν hi ht
  exact fun i => (polygon_near hU S hν hi h1 hk h2 hkν (hn.trans h3.symm) i).trans
    (near_st ((polygon_st hU S hν hi h1 h2).1 i))

lemma limit_mem {t : ℝ} (ht : t ∈ Icc a (a + h)) : limit F a h p ν t ∈ closedBall p r := by
  obtain ⟨h1, h2, -⟩ := place_spec S hν hi ht
  exact (polygon_st hU S hν hi h1 h2).2

/-- Step 2: `|x(t) - x(s)| ≤ M |t - s|`, by taking standard parts. -/
theorem limit_lip {s t : ℝ} (hs : s ∈ Icc a (a + h)) (ht : t ∈ Icc a (a + h)) :
    ‖limit F a h p ν t - limit F a h p ν s‖ ≤ M * |t - s| := by
  obtain ⟨j1, j2, j3⟩ := place_spec S hν hi hs
  obtain ⟨k1, k2, k3⟩ := place_spec S hν hi ht
  have h1 := polygon_lip S hν hi j1 k1 j2 k2
  have hj := limit_near hU S hν hi hs j1 j2 j3
  have hk := limit_near hU S hν hi ht k1 k2 k3
  -- the norm is continuous
  have h2 : Near (hnorm (polygon F a h p ν (place a h ν t) - polygon F a h p ν (place a h ν s)))
      (‖limit F a h p ν t - limit F a h p ν s‖ : ℝ) := by
    obtain ⟨b, hb⟩ := exists_tuple (polygon F a h p ν (place a h ν t))
    obtain ⟨c, hc⟩ := exists_tuple (polygon F a h p ν (place a h ν s))
    have eb : (tuple b : Fin d → Hyper U) = pt fun n => WithLp.toLp 2 fun i => b i n := rfl
    have ec : (tuple c : Fin d → Hyper U) = pt fun n => WithLp.toLp 2 fun i => c i n := rfl
    rw [hb, eb] at hk ⊢
    rw [hc, ec] at hj ⊢
    have hk' := (pt_near hU (b := fun _ => limit F a h p ν t)).mp hk
    have hj' := (pt_near hU (b := fun _ => limit F a h p ν s)).mp hj
    rw [pt_sub, hnorm_pt]
    refine near_mk.mpr fun ε he => ?_
    filter_upwards [hk' (ε / 2) (half_pos he), hj' (ε / 2) (half_pos he)] with n h3 h4
    rw [dist_eq_norm] at h3 h4
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 : Near (time a h ν (place a h ν t) - time a h ν (place a h ν s)) (t - s : ℝ) := by
    have e : ((t - s : ℝ) : Hyper U) = (t : Hyper U) - s := rfl
    have := Infinitesimal.add k3 j3.neg
    rw [Near, e]; convert this using 1; ring
  have h4 : Near |time a h ν (place a h ν t) - time a h ν (place a h ν s)| (|t - s| : ℝ) := by
    refine h3.of_abs_le ?_
    rw [real_abs]; exact abs_abs_sub_abs_le_abs_sub _ _
  rw [← st_eq h2, ← st_eq h4, ← st_real (U := U) M, ← st_mul (isFin_real M) (h4.isFin (isFin_real _))]
  exact st_mono (h2.isFin (isFin_real _)) ((isFin_real M).mul (h4.isFin (isFin_real _))) h1

lemma limit_cont : ContinuousOn (limit F a h p ν) (Icc a (a + h)) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨M, S.posM.le⟩) fun t ht s hs => ?_).continuousOn
  rw [dist_eq_norm, Real.dist_eq]; exact limit_lip hU S hν hi hs ht

/-- `x(a) = p`. -/
lemma limit_start : limit F a h p ν a = p := by
  have ha : a ∈ Icc a (a + h) := left_mem_Icc.mpr (le_add_of_nonneg_right S.posh.le)
  have n0 : (0 : Hyper U) ∈ starNat := by
    have := mk_nat (U := U) fun _ => 0
    simp only [Nat.cast_zero] at this
    exact this
  have h1 := limit_near hU S hν hi ha n0 (lt_of_infinite hν hi 0).le (by
    rw [time, zero_mul, add_zero]; exact Near.refl _)
  obtain ⟨v, rfl⟩ := exists_nat_rep hν
  have e : polygon F a h p (mk fun n => (v n : ℝ)) (0 : Hyper U) = realT p.ofLp :=
    (congrArg _ (by simp; rfl)).trans (polygon_mk v fun _ => 0)
  rw [e] at h1
  ext i; exact (near_real (h1 i)).symm

end Steps

end
end Arche.Lessons.Nonstandard.HyperPolygon
