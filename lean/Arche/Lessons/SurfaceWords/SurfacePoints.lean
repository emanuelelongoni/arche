import Arche.Lessons.SurfaceWords.SideEnds

/-! top.surfaces.words.proof, Step 1, part (a): `|W|` is a closed surface. A point inside a side lies on two
half discs (`sideStar`), and the sectors at a corner are arranged in a cycle (`cornerStar`). -/

open Set Topology unitInterval
open Arche.Lessons.SurfaceWords.Discs Arche.Lessons.SurfaceWords.Words
open Arche.Lessons.SurfaceWords.Words.Gluing Arche.Lessons.SurfaceWords.Points
open Arche.Lessons.SurfaceWords.SectorDisc Arche.Lessons.SurfaceWords.SideEnds
namespace Arche.Lessons.SurfaceWords.SurfacePoints
noncomputable section

variable {α : Type*} [DecidableEq α] {W : Word α}

lemma two_le (hW : IsWord W) : 2 ≤ W.length := by
  have h := WordGroup.pos hW.1
  have := mate_ne hW ⟨0, h⟩
  have k := (mate hW ⟨0, h⟩).2
  by_contra l
  exact this (Fin.ext (show (mate hW ⟨0, h⟩ : ℕ) = 0 by omega))

/-! ### A point inside a side -/

/-- The direction of the side `i`. -/
def sgn (W : Word α) (i : Fin W.length) : ℝ := if W[i].2 then 1 else -1

omit [DecidableEq α] in
lemma sgn_cases (i : Fin W.length) : sgn W i = 1 ∨ sgn W i = -1 := by unfold sgn; split <;> simp

/-- The two half discs at a point inside a side. -/
def sideStar (hW : IsWord W) (i : Fin W.length) (t : I) (ht : ¬ IsEnd t) : Star W 2 := by
  have t0 : (0 : ℝ) < t := lt_of_le_of_ne t.2.1 fun h => ht (Or.inl (Subtype.ext h.symm))
  have t1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Or.inr (Subtype.ext h))
  let r : ℝ := min (t : ℝ) (1 - (t : ℝ)) / 2
  have r2 : 0 < min (t : ℝ) (1 - (t : ℝ)) := lt_min t0 (by linarith)
  have r0 : 0 < r := half_pos r2
  have rt : r < t := lt_of_lt_of_le (half_lt_self r2) (min_le_left _ _)
  have rt' : r < 1 - t := lt_of_lt_of_le (half_lt_self r2) (min_le_right _ _)
  let S (m : ℕ) : Fin W.length := if m % 2 = 0 then i else mate hW i
  let v (m : ℕ) : ℝ := if m % 2 = 0 then 1 else -1
  have v1 (m : ℕ) : v m = 1 ∨ v m = -1 := by simp only [v]; split <;> simp
  have S2 (m : ℕ) : S (m + 1) = mate hW (S m) := by
    simp only [S]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_left (show (m + 1) % 2 = 0 by omega), ite_eq_right (show ¬ m % 2 = 0 by omega), mate_mate]
  have v2 (m : ℕ) : v (m + 1) = -v m := by
    simp only [v]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_left (show (m + 1) % 2 = 0 by omega), ite_eq_right (show ¬ m % 2 = 0 by omega), neg_neg]
  have SS (m m' : ℕ) (h : S m = S m') : m ≡ m' [MOD 2] := by
    have ne := mate_ne hW i
    change m % 2 = m' % 2
    simp only [S] at h
    split_ifs at h
    · omega
    · exact absurd h.symm ne
    · exact absurd h ne
    · omega
  let u (m : ℕ) : ℝ := (S m : ℕ) + dir W[S m].2 t
  -- the point of the sides with the parameter `t + y`
  let q (y : ℝ) : I := projIcc 0 1 zero_le_one (t + y)
  have qv {y : ℝ} (hy : |y| ≤ r) : (q y : ℝ) = t + y ∧ (0 : ℝ) < t + y ∧ (t : ℝ) + y < 1 := by
    have := abs_le.mp hy
    have h1 : (0 : ℝ) < t + y := by linarith
    have h2 : (t : ℝ) + y < 1 := by linarith
    exact ⟨congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨h1.le, h2.le⟩), h1, h2⟩
  have notEnd {y : ℝ} (hy : |y| ≤ r) : ¬ IsEnd (q y) := by
    obtain ⟨h1, h2, h3⟩ := qv hy
    rintro (h | h)
    · rw [h] at h1; exact h2.ne h1
    · rw [h] at h1; exact h3.ne' h1
  have point (m : ℕ) {y : ℝ} (hy : |y| ≤ r) :
      circ W.length (u m + sgn W (S m) * y) = (poly W).path (S m) (q y) := by
    change _ = circ _ (_ + dir W[S m].2 (q y))
    rw [(qv hy).1, add_assoc]
    congr 2
    unfold sgn
    cases W[S m].2 <;> simp [dir]; ring
  have ab (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) : |v m * ρ| ≤ r := by
    rcases v1 m with h | h <;> rw [h] <;> simp [abs_of_nonneg hρ.1, hρ.2]
  have sq (m : ℕ) : sgn W (S m) * sgn W (S m) = 1 := by
    rcases sgn_cases (S m) with h | h <;> rw [h] <;> norm_num
  have plus (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) :
      circ W.length (u m + v m * sgn W (S m) * ρ) = (poly W).path (S m) (q (v m * ρ)) := by
    rw [← point m (ab m hρ)]; congr 2; ring
  have minus (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc 0 r) :
      circ W.length (u m - v m * sgn W (S m) * ρ) = (poly W).path (S m) (q (v (m + 1) * ρ)) := by
    rw [← point m (ab (m + 1) hρ), v2]; congr 2; ring
  exact
  { u := u
    e := fun m => v m * sgn W (S m)
    r := r
    pos := two_pos
    two := two_le hW
    r0 := r0
    r1 := by linarith
    sign := fun m => by
      rcases v1 m with h | h <;> rcases sgn_cases (S m) with k | k <;> rw [h, k] <;> norm_num
    uper := fun m => by simp only [u, S, Nat.add_mod_right]
    eper := fun m => by simp only [S, v, Nat.add_mod_right]
    sep := fun m m' x x' hx hx' h => by
      have key (m : ℕ) {x : ℝ} (hx : |x| ≤ r) : |sgn W (S m) * x| ≤ r ∧
          circ W.length (u m + x) = (poly W).path (S m) (q (sgn W (S m) * x)) := by
        have a : |sgn W (S m) * x| ≤ r := by
          rcases sgn_cases (S m) with h | h <;> rw [h] <;> simpa using hx
        refine ⟨a, ?_⟩
        rw [← point m a, ← mul_assoc, sq, one_mul]
      obtain ⟨a, e⟩ := key m hx
      obtain ⟨a', e'⟩ := key m' hx'
      rw [e, e'] at h
      rcases (regular_poly W).meet _ _ _ _ h with ⟨h, k⟩ | ⟨h, -⟩
      · refine ⟨SS m m' h, ?_⟩
        have k := congrArg Subtype.val k
        rw [(qv a).1, (qv a').1, ← h] at k
        rcases sgn_cases (S m) with e | e <;> rw [e] at k <;> linarith
      · exact absurd h (notEnd a)
    glue := fun m ρ hρ => by
      rw [minus m hρ, plus (m + 1) hρ, S2]
      exact (poly W).pt_eq_of (mate_letter hW _).symm _
    only := fun m ρ hρ p => by
      constructor
      · intro h
        rw [plus m hρ] at h ⊢
        rcases inside_eq hW (notEnd (ab m hρ)) h with h | h
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨m + 1, by unfold Nat.ModEq; omega, ?_⟩)
          rw [minus (m + 1) hρ, S2, v2, v2, neg_neg]; exact h
      · intro h
        rw [minus m hρ] at h ⊢
        rcases inside_eq hW (notEnd (ab (m + 1) hρ)) h with h | h
        · exact Or.inl h
        · refine Or.inr (Or.inl ?_)
          rw [plus (m + 1) hρ, S2]; exact h }

/-! ### A corner -/

omit [DecidableEq α] in
/-- Points near corners are different unless the corners and the distances agree. -/
lemma near_corners {a b : ℕ} {x x' : ℝ} (n : 0 < W.length) (hx : |x| ≤ 1 / 4) (hx' : |x'| ≤ 1 / 4)
    (h : circ W.length (a + x) = circ W.length (b + x')) : a % W.length = b % W.length ∧ x = x' := by
  obtain ⟨c, hc⟩ := (circ_iff n).mp h
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hx'
  have d : (a : ℤ) - b - c * W.length = 0 := by
    have e : (((a : ℤ) - b - c * W.length : ℤ) : ℝ) = x' - x := by push_cast; linarith
    have b1 : (((a : ℤ) - b - c * W.length : ℤ) : ℝ) < 1 := by rw [e]; linarith
    have b2 : (-1 : ℝ) < (((a : ℤ) - b - c * W.length : ℤ) : ℝ) := by rw [e]; linarith
    have c1 : (a : ℤ) - b - c * W.length < 1 := by exact_mod_cast b1
    have c2 : -1 < (a : ℤ) - b - c * W.length := by exact_mod_cast b2
    omega
  have d' : (a : ℝ) - b - c * W.length = 0 := by exact_mod_cast d
  refine ⟨?_, by linarith⟩
  exact Nat.modEq_iff_dvd.mpr ⟨-c, by linarith⟩

/-- The sectors at a corner, in the order in which one passes them. -/
def cornerStar (hW : IsWord W) (d : End W) : Star W (Function.minimalPeriod (turn hW) d) := by
  have n := WordGroup.pos hW.1
  let D (m : ℕ) : End W := (turn hW)^[m] d
  let k := Function.minimalPeriod (turn hW) d
  have per : d ∈ Function.periodicPts (turn hW) := Orbits.periodic _ d
  have Dk (m : ℕ) : D (m + k) = D m := Function.iterate_add_minimalPeriod_eq
  have D1 (m : ℕ) : D (m + 1) = glued hW (across (D m)) := Function.iterate_succ_apply' _ _ _
  -- the points near the corner on the two sides of a sector
  let q {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 4)) : I := ⟨ρ, hρ.1, by linarith [hρ.2]⟩
  have plus (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 4)) :
      circ W.length (corner W (D m) + dirn (D m) * ρ) = (poly W).path (D m).1 (near (D m).2 (q hρ)) :=
    (at_end (D m) (q hρ)).symm
  have minus (m : ℕ) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 4)) :
      circ W.length (corner W (D m) - dirn (D m) * ρ) =
        (poly W).path (across (D m)).1 (near (across (D m)).2 (q hρ)) := (at_across (D m) (q hρ)).symm
  have notEnd (b : Bool) {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) (1 / 4)) (h0 : ρ ≠ 0) : ¬ IsEnd (near b (q hρ)) := by
    have := hρ.2
    rintro (h | h) <;> have h := congrArg Subtype.val h <;> cases b <;> simp [near, q] at h <;>
      first | exact h0 h | linarith
  -- the ends that are glued to `d` are these ones
  have all (e e' : End W) (h : Relation.EqvGen (EndRel (poly W)) e e') :
      (∃ m, e = D m ∨ e = across (D m)) ↔ ∃ m, e' = D m ∨ e' = across (D m) := by
    have sym (e : End W) : (∃ m, e = D m ∨ e = across (D m)) → ∃ m, across e = D m ∨ across e = across (D m) := by
      rintro ⟨m, rfl | rfl⟩
      · exact ⟨m, Or.inr rfl⟩
      · exact ⟨m, Or.inl (across_across _)⟩
    have glu (e : End W) : (∃ m, e = D m ∨ e = across (D m)) →
        ∃ m, glued hW e = D m ∨ glued hW e = across (D m) := by
      rintro ⟨m, rfl | rfl⟩
      · refine ⟨m + (k - 1), Or.inr ?_⟩
        have kp : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts per
        have := D1 (m + (k - 1))
        rw [add_assoc, Nat.sub_add_cancel kp, Dk] at this
        rw [this, glued_glued]
      · exact ⟨m + 1, Or.inl (D1 m).symm⟩
    have one (e e' : End W) (h : EndRel (poly W) e e') (hm : ∃ m, e = D m ∨ e = across (D m)) :
        ∃ m, e' = D m ∨ e' = across (D m) := by
      rcases h with ⟨h, k⟩ | h
      · rcases (letter_iff hW e.1 e'.1).mp h.symm with l | l
        · rwa [show e' = e from Prod.ext l k.symm]
        · rw [show e' = glued hW e from Prod.ext l k.symm]; exact glu e hm
      · rw [path_tip, path_tip] at h
        have := near_corners (x := 0) (x' := 0) n (by norm_num) (by norm_num) (by simpa using h)
        rcases (corner_iff e e').mp this.1 with rfl | rfl
        exacts [hm, sym e hm]
    induction h with
    | rel e e' h =>
      refine ⟨one e e' h, one e' e ?_⟩
      rcases h with ⟨h, k⟩ | h
      exacts [Or.inl ⟨h.symm, k.symm⟩, Or.inr h.symm]
    | refl e => rfl
    | symm e e' h ih => exact ih.symm
    | trans a b c h k ih ih' => exact ih.trans ih'
  -- a point that is glued to a corner of these ones is one of them
  have center (e : End W) (he : ∃ m, e = D m ∨ e = across (D m)) (p : Disc)
      (h : (poly W).pt ((poly W).path e.1 (tip e.2)) = (poly W).pt p) :
      ∃ m, p = circ W.length (corner W (D m)) := by
    obtain ⟨e', rfl⟩ : ∃ e' : End W, p = (poly W).path e'.1 (tip e'.2) := by
      rcases (pt_eq (regular_poly W)).mp h with h | ⟨a, b, t, -, h1, h2⟩ | ⟨-, ⟨b, t, ht, h2⟩, -⟩
      · exact ⟨e, h.symm⟩
      · have ht : IsEnd t := by
          rcases (regular_poly W).meet _ _ _ _ h1 with ⟨-, h⟩ | ⟨-, h⟩
          exacts [h ▸ isEnd_tip _, h]
        obtain ⟨c, rfl⟩ := ht.eq_tip
        exact ⟨(b, c), h2⟩
      · obtain ⟨c, rfl⟩ := ht.eq_tip
        exact ⟨(b, c), h2⟩
    obtain ⟨m, hm⟩ := (all e e' ((ends_eq (regular_poly W) e e').mp h)).mp he
    refine ⟨m, ?_⟩
    rw [path_tip]
    have hc : corner W (D m) % W.length = corner W e' % W.length := (corner_iff _ _).mpr hm
    rw [← circ_nat n (corner W e'), ← hc, circ_nat n]
  have tip_eq (e : End W) : (poly W).path e.1 (tip e.2) = circ W.length (corner W e) := path_tip W e
  exact
  { u := fun m => corner W (D m)
    e := fun m => dirn (D m)
    r := 1 / 4
    pos := Function.minimalPeriod_pos_of_mem_periodicPts per
    two := two_le hW
    r0 := by norm_num
    r1 := by norm_num
    sign := fun m => by unfold dirn; split <;> simp
    uper := fun m => congrArg (fun e => ((corner W e : ℕ) : ℝ)) (Dk m)
    eper := fun m => congrArg dirn (Dk m)
    sep := fun m m' x x' hx hx' h => by
      obtain ⟨hc, rfl⟩ := near_corners n hx hx' h
      refine ⟨?_, rfl⟩
      rcases (corner_iff _ _).mp hc with h | h
      · have kp : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts per
        have h : D (m' % k) = D (m % k) := by
          have e (m : ℕ) : D (m % k) = D m := Function.iterate_mod_minimalPeriod_eq
          rw [e, e]; exact h
        exact (Function.iterate_injOn_Iio_minimalPeriod (Nat.mod_lt _ kp) (Nat.mod_lt _ kp) h).symm
      · exact absurd h (turn_ne hW d m' m)
    glue := fun m ρ hρ => by
      rw [minus m hρ, plus (m + 1) hρ, D1]
      exact (poly W).pt_eq_of (mate_letter hW _).symm _
    only := fun m ρ hρ p => by
      by_cases h0 : ρ = 0
      · subst h0
        simp only [mul_zero, add_zero, sub_zero, true_and]
        have (h : (poly W).pt (circ W.length (corner W (D m))) = (poly W).pt p) :=
          center (D m) ⟨m, Or.inl rfl⟩ p (by rw [tip_eq]; exact h)
        exact ⟨fun h => Or.inr (Or.inr (this h)), fun h => Or.inr (Or.inr (this h))⟩
      constructor
      · intro h
        rw [plus m hρ] at h ⊢
        rcases inside_eq hW (notEnd _ hρ h0) h with h | h
        · exact Or.inl h
        · have kp : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts per
          have e := D1 (m + (k - 1))
          rw [add_assoc, Nat.sub_add_cancel kp, Dk] at e
          refine Or.inr (Or.inl ⟨m + (k - 1), ?_, ?_⟩)
          · rw [add_assoc, Nat.sub_add_cancel kp]; simp [Nat.ModEq, k]
          · rw [minus _ hρ, h]
            have e1 : across (D (m + (k - 1))) = glued hW (D m) := by rw [e, glued_glued]
            rw [e1]; rfl
      · intro h
        rw [minus m hρ] at h ⊢
        rcases inside_eq hW (notEnd _ hρ h0) h with h | h
        · exact Or.inl h
        · refine Or.inr (Or.inl ?_)
          rw [plus (m + 1) hρ, h, D1]; rfl }

/-- top.surfaces.words.proof, Step 1. For each word `|W|` is compact, connected and Hausdorff, and each
point has a neighbourhood that is homeomorphic to an open disc. -/
theorem closed_surface (hW : IsWord W) : CompactSpace (Surface W) ∧ ConnectedSpace (Surface W) ∧
    T2Space (Surface W) ∧ ∀ x : Surface W, Flat x := by
  refine ⟨inferInstance, inferInstance, inferInstance, ?_⟩
  rintro ⟨p⟩
  by_cases hp : ‖(p : ℂ)‖ < 1
  · exact flat_inner hp
  · have h1 : ‖(p : ℂ)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp p.2) (not_lt.mp hp)
    -- the point lies on a side
    obtain ⟨x, hx⟩ := (WordGroup.border_iff hW.1 p).mp h1
    obtain ⟨⟨a, t⟩, h⟩ := WordGroup.surjective_sides hW.1 (WordGroup.bp W x)
    have h : (poly W).pt ((poly W).path (WordGroup.side W a) t) = (poly W).pt p :=
      (congrArg Subtype.val h).trans hx
    change Flat ((poly W).pt p)
    rw [← h]
    by_cases ht : IsEnd t
    · obtain ⟨b, rfl⟩ := ht.eq_tip
      rw [path_tip W (WordGroup.side W a, b)]
      exact StarDisc.disc (cornerStar hW (WordGroup.side W a, b))
    · have := StarDisc.disc (sideStar hW (WordGroup.side W a) t ht)
      exact this

end
end Arche.Lessons.SurfaceWords.SurfacePoints
