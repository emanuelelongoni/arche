import Arche.Lessons.Tilings.AztecPaths

/-!
# The recursion for the families of Schröder paths

These are the steps 3 and 4 of `comb.tilings.aztec.proof`.
-/

namespace Arche.Lessons.Tilings.Aztec

open Schroeder Schroeder.Step

/-- Two steps up before and two steps down after the path. -/
def lift (w : List Step) : List Step := U :: U :: w ++ [D, D]

lemma above_on {i k : ℕ} {w : List Step} (h : IsPath k w) {v : Pt} (hv : On (src i) w v) :
    0 ≤ v.2 := by
  obtain ⟨u, t, e, rfl⟩ := hv
  simpa [go, src] using h.above u t e

/-- The vertices of the longer path. -/
lemma on_lift {i : ℕ} {w : List Step} (h : IsPath (i + i + 1) w) {v : Pt} :
    On (src (i + 1)) (lift w) v ↔
      (v.2 = 0 ∧ (v.1 = -(2 * i + 3) ∨ v.1 = 2 * i + 3)) ∨
      (v.2 = 1 ∧ (v.1 = -(2 * i + 2) ∨ v.1 = 2 * i + 2)) ∨
      (2 ≤ v.2 ∧ On (src i) w (v.1, v.2 - 2)) := by
  have hw := h.width
  have hh := h.height
  push_cast at hw
  have mid : On (go (go (src (i + 1)) [U]) [U]) w v ↔ 2 ≤ v.2 ∧ On (src i) w (v.1, v.2 - 2) := by
    constructor
    · rintro ⟨u, t, e, rfl⟩
      have := h.above u t e
      refine ⟨by simp [go, src, dy]; omega, u, t, e, ?_⟩
      ext
      · simp [go, src, dx]; ring
      · simp [go, src, dy]
    · rintro ⟨-, u, t, e, h⟩
      refine ⟨u, t, e, ?_⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [go, src] at h1 h2
      ext <;> simp [go, src, dx, dy] <;> omega
  rw [lift, on_append, on_cons, on_cons, mid, on_cons, on_cons, on_nil]
  simp only [Prod.ext_iff, go, src, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy, hw, hh]
  constructor
  · rintro ((h | h | h) | h | h | h)
    · left; omega
    · right; left; push_cast at h; omega
    · exact Or.inr (Or.inr h)
    · by_cases e : 2 ≤ v.2
      · refine Or.inr (Or.inr ⟨e, w, [], by simp, ?_⟩)
        push_cast at h
        ext <;> simp [go, hw, hh] <;> omega
      · push_cast at h; omega
    · right; left; push_cast at h; omega
    · left; push_cast at h; omega
  · push_cast
    rintro (⟨h, h' | h'⟩ | ⟨h, h' | h'⟩ | h)
    · left; left; omega
    · right; right; right; omega
    · left; right; left; omega
    · right; right; left; omega
    · exact Or.inl (Or.inr (Or.inr h))

lemma lift_ok {i : ℕ} {w : List Step} (h : IsPath (i + i + 1) w) :
    Ok True ((i + 1) + (i + 1) + 1) (lift w) := by
  have hw := h.width
  push_cast at hw
  refine ⟨⟨by simp [lift, dx, hw]; ring, by simp [lift, dy, h.height], fun u t e => ?_⟩, ?_⟩
  · have := (on_lift h).1 (⟨u, t, e, rfl⟩ : On (src (i + 1)) (lift w) (go (src (i + 1)) u))
    simp only [go, src] at this
    omega
  · rintro - ⟨u, t, e, hu⟩
    rcases u with _ | ⟨x, _ | ⟨y, u⟩⟩
    · simp [lift] at e
    · simp [lift] at e
    · obtain ⟨rfl, rfl, e1⟩ : U = x ∧ U = y ∧ w ++ [D, D] = u ++ F :: t := by
        simpa [lift] using e
      simp [dy] at hu
      rcases List.append_eq_append_iff.1 e1 with ⟨c, -, e'⟩ | ⟨c, e', -⟩
      · have : F ∈ [D, D] := e' ▸ by simp
        simp at this
      · have := h.above u c e'
        omega

/-- The family with one more path. -/
def longer {n : ℕ} (π : Fin n → List Step) : Fin (n + 1) → List Step :=
  Fin.cons [U, D] fun i => lift (π i)

lemma on_hat {v : Pt} : On (src 0) [U, D] v ↔
    (v.2 = 0 ∧ (v.1 = -1 ∨ v.1 = 1)) ∨ (v.2 = 1 ∧ v.1 = 0) := by
  rw [on_cons, on_cons, on_nil]
  simp only [Prod.ext_iff, go, src, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy]
  push_cast
  omega

lemma hat_ok : Ok True 1 [U, D] := by
  refine ⟨⟨by simp [dx], by simp [dy], fun u t e => ?_⟩, ?_⟩
  · have := on_hat.1 (⟨u, t, e, rfl⟩ : On (src 0) [U, D] (go (src 0) u))
    simp only [go, src] at this
    omega
  · rintro - ⟨u, t, e, -⟩
    have : F ∈ [U, D] := e ▸ by simp
    simp at this

lemma longer_mem {n : ℕ} {π : Fin n → List Step} (h : π ∈ Family False n) :
    longer π ∈ Family True (n + 1) := by
  obtain ⟨ok, dis⟩ := h
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact hat_ok
    · simpa [longer] using lift_ok (ok i).1
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _ v hv hv'
      have a := on_hat.1 (by simpa [longer] using hv)
      have b := (on_lift (ok j).1).1 (by simpa [longer] using hv')
      omega
    · intro _ v hv hv'
      have a := on_hat.1 (by simpa [longer] using hv')
      have b := (on_lift (ok i).1).1 (by simpa [longer] using hv)
      omega
    · intro ne v hv hv'
      have a := (on_lift (ok i).1).1 (by simpa [longer] using hv)
      have b := (on_lift (ok j).1).1 (by simpa [longer] using hv')
      have ne' : i ≠ j := fun e => ne (e ▸ rfl)
      have ne'' : (i : ℕ) ≠ j := fun e => ne' (Fin.ext e)
      by_cases two : 2 ≤ v.2
      · exact dis i j ne' _ (by have : On _ _ _ := (a.resolve_left (by omega)).resolve_left (by omega) |>.2; exact this)
          (by have : On _ _ _ := (b.resolve_left (by omega)).resolve_left (by omega) |>.2; exact this)
      · omega

/-- A path without a level step on the axis begins with a step up. -/
lemma begins {k : ℕ} (hk : 1 ≤ k) {w : List Step} (h : Ok True k w) : ∃ w', w = U :: w' := by
  obtain ⟨p, f⟩ := h
  cases w with
  | nil => have := p.width; simp at this; omega
  | cons s w =>
    cases s with
    | U => exact ⟨w, rfl⟩
    | D => have := p.above [D] w rfl; simp [dy] at this
    | F => exact absurd ⟨[], w, rfl, rfl⟩ (f trivial)

/-- It ends with a step down. -/
lemma finishes {k : ℕ} (hk : 1 ≤ k) {w : List Step} (h : Ok True k w) :
    ∃ w', w = w' ++ [D] := by
  obtain ⟨p, f⟩ := h
  rcases List.eq_nil_or_concat w with rfl | ⟨w, s, rfl⟩
  · have := p.width; simp at this; omega
  · rw [List.concat_eq_append] at p f ⊢
    have h1 := p.height
    have h2 := p.above w [s] rfl
    cases s with
    | D => exact ⟨w, rfl⟩
    | U => simp [dy] at h1; omega
    | F => exact absurd ⟨w, [], rfl, by simpa [dy] using h1⟩ (f trivial)

/-- The second and the last but one vertex of a path of the family. -/
lemma second {i : ℕ} {w : List Step} (h : Ok True (i + i + 1) w) :
    On (src i) w (-(2 * i), 1) ∧ On (src i) w (2 * i, 1) := by
  constructor
  · obtain ⟨w', rfl⟩ := begins (by omega) h
    exact ⟨[U], w', rfl, by simp [go, src, dx, dy]⟩
  · obtain ⟨w', rfl⟩ := finishes (by omega) h
    have h1 := h.1.width
    have h2 := h.1.height
    simp [dx, dy] at h1 h2
    exact ⟨w', [D], rfl, by simp only [go, src]; ext <;> simp only <;> omega⟩

/-- In a family without level steps on the axis, every path after the first one begins with two
steps up, ends with two steps down, and does not go below the height `2` between them. -/
lemma shape {n : ℕ} {π : Fin (n + 1) → List Step} (h : π ∈ Family True (n + 1)) (i : Fin n) :
    ∃ w, π i.succ = lift w ∧ IsPath (i + i + 1) w := by
  obtain ⟨ok, dis⟩ := h
  -- the points of the height `1` and the ends that belong to the paths below
  have low : ∀ j : ℕ, j ≤ i → ∀ v : Pt, On (src (i + 1)) (π i.succ) v →
      v ≠ (-(2 * (j : ℤ)), 1) ∧ v ≠ (2 * (j : ℤ), 1) ∧ v ≠ src j ∧ v ≠ snk j := by
    intro j hj v hv
    have hjn : j < n + 1 := by omega
    have o := ok ⟨j, hjn⟩
    have no := dis i.succ ⟨j, hjn⟩ (by intro e; have := congrArg Fin.val e; simp at this; omega) v
      (by simpa using hv)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact no (second o).1
    · exact no (second o).2
    · exact no (On.start _ _)
    · have e : go (src j) (π ⟨j, hjn⟩) = snk j := ((ok_iff _ _ _).1 o).1.symm
      exact no (e ▸ On.last _ _)
  have oi : Ok True ((i + 1) + (i + 1) + 1) (π i.succ) := by simpa using ok i.succ
  generalize π i.succ = w at low oi
  have hw := oi.1.width
  have hh := oi.1.height
  -- the beginning
  obtain ⟨w1, rfl⟩ := begins (by omega) oi
  obtain ⟨w2, rfl⟩ : ∃ w2, w1 = U :: w2 := by
    cases w1 with
    | nil => simp [dy] at hh
    | cons s w2 =>
      have b := low i le_rfl (go (src (i + 1)) [U, s]) ⟨[U, s], w2, rfl, rfl⟩
      cases s with
      | U => exact ⟨w2, rfl⟩
      | D => exact absurd (by simp [go, src, dx, dy]; ring) b.2.2.1
      | F => exact absurd (by simp [go, src, dx, dy]; ring) b.1
  -- the end
  obtain ⟨w3, e3⟩ := finishes (by omega) oi
  obtain ⟨w4, rfl⟩ : ∃ w4, w3 = w4 ++ [D] := by
    rcases List.eq_nil_or_concat w3 with rfl | ⟨w4, s, rfl⟩
    · simp at e3
    · rw [List.concat_eq_append] at e3 ⊢
      have b := low i le_rfl (go (src (i + 1)) w4) ⟨w4, [s, D], by rw [e3]; simp, rfl⟩
      rw [e3] at hw hh
      push_cast at hw
      cases s with
      | D => exact ⟨w4, rfl⟩
      | U =>
        simp [dx, dy] at hw hh
        exact absurd (by simp only [go, src, snk]; ext <;> simp only <;> push_cast <;> omega)
          b.2.2.2
      | F =>
        simp [dx, dy] at hw hh
        exact absurd (by simp only [go, src]; ext <;> simp only <;> push_cast <;> omega) b.2.1
  obtain ⟨w, rfl⟩ : ∃ w, w4 = U :: U :: w := by
    rcases w4 with _ | ⟨x, _ | ⟨y, w⟩⟩
    · simp at e3
    · simp at e3
    · obtain ⟨rfl, rfl, -⟩ : U = x ∧ U = y ∧ _ := by simpa using e3
      exact ⟨w, rfl⟩
  obtain rfl : w2 = w ++ [D, D] := by simpa using e3
  refine ⟨w, rfl, ?_⟩
  push_cast at hw
  simp [dx, dy] at hw hh
  have width : wd w = 2 * (i + i + 1) := by omega
  refine ⟨by push_cast; exact width, by omega, ?_⟩
  -- not below the height `2`
  intro u
  induction u using List.reverseRecOn with
  | nil => intro t _; simp
  | append_singleton u s ih =>
    rintro t rfl
    have h0 := ih (s :: t) (by simp)
    by_contra neg
    have one : ht (u ++ [s]) = -1 := by
      revert neg; cases s <;> simp [dy] <;> omega
    have w0 := wd_nonneg (u ++ [s])
    have w5 := wd_nonneg t
    rw [wd_append] at width
    -- the parity of a vertex
    have par : ∀ u : List Step, (wd u + ht u) % 2 = 0 := by
      intro u
      induction u with
      | nil => simp
      | cons x u ih => rw [wd_cons, ht_cons]; cases x <;> simp only [dx, dy] <;> omega
    have p := par (u ++ [s])
    have v := fun j hj => low j hj (go (src (i + 1)) (U :: U :: (u ++ [s])))
      ⟨U :: U :: (u ++ [s]), t ++ [D, D], by simp, rfl⟩
    have g : go (src (i + 1)) (U :: U :: (u ++ [s])) = (-(2 * i + 1) + wd (u ++ [s]), 1) := by
      rw [go, wd_cons, wd_cons, ht_cons, ht_cons, one]
      ext <;> simp only [src, dx, dy] <;> push_cast <;> ring
    rw [g] at v
    have v' := v ((-(2 * i + 1) + wd (u ++ [s])).natAbs / 2) (by omega)
    have h1 := v'.1
    have h2 := v'.2.1
    simp only [ne_eq, Prod.mk.injEq, and_true] at h1 h2
    omega

/-- Step 3. Remove the first path and the first two and last two steps of the others. -/
theorem S_succ (n : ℕ) : S (n + 1) = P n := by
  have bij : Set.BijOn longer (Family False n) (Family True (n + 1)) := by
    refine ⟨fun π h => longer_mem h, ?_, ?_⟩
    · intro π _ π' _ e
      funext i
      have := congrFun e i.succ
      simpa [longer, lift] using this
    · intro π h
      choose w hw hp using shape h
      refine ⟨w, ⟨fun i => ⟨hp i, False.elim⟩, ?_⟩, ?_⟩
      · intro i j ne v hv hv'
        refine h.2 i.succ j.succ (fun e => ne (Fin.succ_injective _ e)) (v.1, v.2 + 2) ?_ ?_
        · rw [hw, Fin.val_succ, on_lift (hp i)]
          exact Or.inr (Or.inr ⟨by have := above_on (hp i) hv; simp only; omega, by simpa using hv⟩)
        · rw [hw, Fin.val_succ, on_lift (hp j)]
          exact Or.inr (Or.inr ⟨by have := above_on (hp i) hv; simp only; omega, by simpa using hv'⟩)
      · funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · -- the first path is `U D`
          have o := h.1 0
          simp only [Fin.val_zero, zero_add] at o
          obtain ⟨w', e⟩ := begins le_rfl o
          rw [e] at o
          have h1 := o.1.width
          have h2 := o.1.height
          rcases w' with _ | ⟨s, w''⟩
          · simp [dy] at h2
          · have := length_le w''
            simp [dx] at h1
            obtain rfl : w'' = [] := List.length_eq_zero_iff.1 (by
              cases s <;> simp only at h1 <;> omega)
            rw [e]
            cases s <;> simp [dy] at h2
            rfl
        · simp [longer, hw]
  rw [S, P, ← bij.image_eq, bij.injOn.ncard_image]

/-- By `r k = 2 s k` every row of the first determinant is twice that of the second. -/
lemma P_eq (n : ℕ) : P n = 2 ^ n * S n := by
  have : (Matrix.of fun i j : Fin n => (r (i + j + 1) : ℤ)) =
      (2 : ℤ) • Matrix.of fun i j : Fin n => (s (i + j + 1) : ℤ) := by
    ext i j
    simp [(Schroeder.certificate.2.2 (i + j + 1) (by omega))]
  have h := P_det n
  rw [this, Matrix.det_smul, ← S_det, Fintype.card_fin] at h
  exact_mod_cast h

lemma P_zero : P 0 = 1 := by
  have : Family False 0 = {fun i => i.elim0} := by
    ext π
    simp only [Set.mem_singleton_iff]
    exact ⟨fun _ => funext fun i => i.elim0, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  rw [P, this, Set.ncard_singleton]

/-- Step 4. -/
theorem P_value (n : ℕ) : P n = 2 ^ (n * (n + 1) / 2) := by
  induction n with
  | zero => simp [P_zero]
  | succ n ih =>
    rw [P_eq, S_succ, ih, ← pow_add]
    congr 1
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by norm_num)]
    ring

end Arche.Lessons.Tilings.Aztec
