import Arche.Lessons.Tilings.AztecTilings

/-!
# Follow the dominoes of a tiling from left to right

This is the second half of the bijection in step 1 of `comb.tilings.aztec.proof`: every tiling of
the region `big n` comes from exactly one family of paths.
-/

namespace Arche.Lessons.Tilings.Aztec

open Schroeder Schroeder.Step Shared Counts
open scoped Classical

/-! ### From a tiling to a family of paths -/

/-- All steps of the word `w` from `p` belong to dominoes of `T`. -/
def Follows (T : Finset (Finset Cell)) (p : Cell) (w : List Step) : Prop :=
  ∀ u s t, w = u ++ s :: t → dom (go p u) s ∈ T

lemma follows_cons {T : Finset (Finset Cell)} {p : Cell} {s : Step} {w : List Step} :
    Follows T p (s :: w) ↔ dom p s ∈ T ∧ Follows T (go p [s]) w := by
  constructor
  · intro h
    refine ⟨by simpa using h [] s w rfl, fun u s' t e => ?_⟩
    rw [← go_cons]
    exact h (s :: u) s' t (by simp [e])
  · rintro ⟨h1, h2⟩ u s' t e
    cases u with
    | nil =>
      obtain ⟨rfl, rfl⟩ : s = s' ∧ w = t := by simpa using e
      simpa using h1
    | cons x u =>
      obtain ⟨rfl, rfl⟩ : s = x ∧ w = u ++ s' :: t := by simpa using e
      rw [go_cons]
      exact h2 u s' t rfl

lemma follows_append {T : Finset (Finset Cell)} {p : Cell} {w w' : List Step}
    (h : Follows T p (w ++ w')) : Follows T p w := by
  rintro u s t rfl
  exact h u s (t ++ w') (by simp)

section
variable {n : ℕ} {T : Finset (Finset Cell)} (hT : IsTiling (big n) T)
include hT

lemma step_unique {p : Cell} {s s' : Step} (h : dom p s ∈ T) (h' : dom p s' ∈ T) : s = s' :=
  white_injective (hT.partner_unique h h')

lemma origin_unique {p p' : Cell} {s s' : Step} (h : dom p s ∈ T) (h' : dom p' s' ∈ T)
    (g : go p [s] = go p' [s']) : p = p' := by
  have e : white p s = white p' s' := by simp only [white, g]
  rw [dom, Finset.pair_comm] at h h'
  rw [← e] at h'
  exact hT.partner_unique h h'

/-- The tiling determines the path. -/
lemma follows_unique : ∀ (w w' : List Step) (p : Cell), Follows T p w → Follows T p w' →
    wd w = wd w' → w = w' := by
  intro w
  induction w with
  | nil => intro w' p _ _ e; exact (eq_nil_of_wd (by simp at e; omega)).symm
  | cons s w ih =>
    intro w' p h h' e
    cases w' with
    | nil => exact eq_nil_of_wd (by rw [e]; simp)
    | cons s' w' =>
      obtain ⟨h1, h2⟩ := follows_cons.1 h
      obtain ⟨h1', h2'⟩ := follows_cons.1 h'
      obtain rfl := step_unique hT h1 h1'
      rw [wd_cons, wd_cons] at e
      rw [ih w' _ h2 h2' (by omega)]

/-- Follow the dominoes to the right, until the axis is reached. -/
lemma follow : ∀ (m : ℕ) (p : Cell), p ∈ big n → (p.1 + p.2) % 2 = 1 →
    ({p, before p} : Finset Cell) ∉ T → 2 * n - p.1 ≤ m →
    ∃ w, ∃ j < n, Follows T p w ∧ go p w = snk j ∧ ∀ u t, w = u ++ t → 0 ≤ p.2 + ht u := by
  intro m
  induction m with
  | zero => intro p hp _ _ hm; have := mem_big.1 hp; push_cast at hm; omega
  | succ m ih =>
    intro p hp o nl hm
    obtain ⟨d, hd⟩ := hT.partner hp
    rcases neighbour (hT.adj hd) with rfl | ⟨s, rfl⟩
    · exact absurd hd nl
    have b := mem_big.1 (hT.right_mem hd)
    have b0 := mem_big.1 hp
    have oq := go_odd o [s]
    have adv : p.1 < (go p [s]).1 := by cases s <;> simp [go, dx]
    simp only [white] at b
    by_cases z : (go p [s]).2 = 0
    · -- the end of a lower row
      refine ⟨[s], (((go p [s]).1 - 1) / 2).toNat, by omega, ?_, ?_, ?_⟩
      · refine follows_cons.2 ⟨hd, fun u s' t e => by simp at e⟩
      · ext <;> simp only [snk] <;> omega
      · intro u t e
        rcases u with _ | ⟨x, u⟩
        · simpa using b0.1
        · obtain ⟨rfl, e'⟩ : s = x ∧ [] = u ++ t := by simpa using e
          obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.1 e'.symm
          exact z.ge
    · obtain ⟨w, j, hj, h1, h2, h3⟩ := ih (go p [s]) (mem_big.2 (by omega)) oq (fun h => by
        have e : before (go p [s]) = white p s := rfl
        rw [Finset.pair_comm, e] at h
        have h' : ({white p s, p} : Finset Cell) ∈ T := by rw [Finset.pair_comm]; exact hd
        have := congrArg Prod.fst (hT.partner_unique h h')
        omega) (by push_cast at hm; omega)
      refine ⟨s :: w, j, hj, follows_cons.2 ⟨hd, h1⟩, by rw [go_cons, h2], ?_⟩
      intro u t e
      rcases u with _ | ⟨x, u⟩
      · simpa using b0.1
      · obtain ⟨rfl, e'⟩ : s = x ∧ w = u ++ t := by simpa using e
        have := h3 u t e'
        simp only [go, ht_cons, ht_nil] at this
        rw [ht_cons]; omega

omit hT in
lemma src_mem {i : ℕ} (hi : i < n) : src i ∈ big n :=
  mem_big.2 ⟨by simp only [src]; omega, by simp only [src]; omega, by simp only [src]; omega,
    fun _ => Or.inl (by simp only [src]; constructor <;> omega)⟩

omit hT in
lemma before_src (i : ℕ) : before (src i) ∉ big n := fun h => by
  have := (mem_big.1 h).2.2.2 rfl
  simp only [before, src] at this; omega

lemma no_arrival {i : ℕ} {p : Cell} {s : Step} (h : dom p s ∈ T) : go p [s] ≠ src i := fun e => by
  have := hT.right_mem h
  rw [show white p s = before (src i) by rw [← e]; rfl] at this
  exact before_src i this

/-- Paths from different starting points have no common vertex, since each step can be followed
backwards. -/
lemma common_start {i j : ℕ} (u : List Step) : ∀ u' : List Step, Follows T (src i) u →
    Follows T (src j) u' → go (src i) u = go (src j) u' → i = j := by
  induction u using List.reverseRecOn with
  | nil =>
    intro u' _ h' g
    rcases List.eq_nil_or_concat u' with rfl | ⟨u', s, rfl⟩
    · simp only [go_nil, src, Prod.mk.injEq] at g; omega
    · rw [List.concat_eq_append] at h' g
      rw [go_append, go_nil] at g
      exact absurd g.symm (no_arrival hT (h' u' s [] rfl))
  | append_singleton u s ih =>
    intro u' h h' g
    rcases List.eq_nil_or_concat u' with rfl | ⟨u', s', rfl⟩
    · rw [go_append, go_nil] at g
      exact absurd g (no_arrival hT (h u s [] rfl))
    · rw [List.concat_eq_append] at h' g
      rw [go_append, go_append] at g
      exact ih u' (follows_append h) (follows_append h')
        (origin_unique hT (h u s [] rfl) (h' u' s' [] rfl) g)

/-- Every tiling of the region comes from a family of paths. -/
theorem exists_family : ∃ π ∈ Family False n, tilingOf π = T := by
  have ex : ∀ i : Fin n, ∃ w, ∃ j : Fin n, Follows T (src i) w ∧ go (src i) w = snk j ∧
      ∀ u t, w = u ++ t → 0 ≤ (src i).2 + ht u := by
    intro i
    obtain ⟨w, j, hj, h⟩ := follow hT (2 * n - (src i).1).toNat (src i) (src_mem i.2)
      (src_odd i) (fun h => before_src i (hT.right_mem h)) (by omega)
    exact ⟨w, ⟨j, hj⟩, h⟩
  choose w j hf hj ha using ex
  have sep : ∀ i i' : Fin n, i ≠ i' → ∀ v, On (src i) (w i) v → ¬ On (src i') (w i') v := by
    rintro i i' ne v ⟨u, t, e, g⟩ ⟨u', t', e', g'⟩
    exact ne (Fin.ext (common_start hT u u' (follows_append (e ▸ hf i))
      (follows_append (e' ▸ hf i')) (g.trans g'.symm)))
  -- the ends are different, and the paths do not cross, so the `i`-th path ends at `snk i`
  have inj : Function.Injective j := by
    intro i i' e
    by_contra ne
    refine sep i i' ne (snk (j i)) (hj i ▸ On.last _ _) ?_
    rw [e, ← hj i']; exact On.last _ _
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective j (Finite.injective_iff_bijective.1 inj)
  have path : ∀ i : Fin n, Ok False ((i : ℕ) + (j i : ℕ) + 1) (w i) := fun i =>
    (ok_iff _ _ _).2 ⟨(hj i).symm, ha i, False.elim⟩
  have one : σ⁻¹ = 1 := by
    refine matched σ⁻¹ (fun k => w (σ⁻¹ k)) (fun k => ?_) (fun k l ne => ?_)
    · have := (path (σ⁻¹ k)).1
      rwa [show j (σ⁻¹ k) = k from σ.apply_symm_apply k] at this
    · exact sep _ _ fun e => ne (σ⁻¹.injective e)
  have fix : ∀ i, j i = i := fun i => by
    have : σ = 1 := inv_eq_one.1 one
    exact DFunLike.congr_fun this i
  have fam : w ∈ Family False n := ⟨fun i => by have := path i; rwa [fix i] at this, sep⟩
  refine ⟨w, fam, (tilingOf_tiling fam).eq_of_subset hT ?_⟩
  -- a black square whose domino does not go to the left is visited
  have reach : ∀ (m : ℕ) (p : Cell) (s : Step), (p.1 + p.2) % 2 = 1 → dom p s ∈ T →
      p.1 + 2 * n ≤ m → Visited w p := by
    intro m
    induction m with
    | zero =>
      intro p s o h hm
      have := mem_big.1 (hT.left_mem h)
      push_cast at hm; omega
    | succ m ih =>
      intro p s o h hm
      by_contra nv
      have hc := left_inside (hT.left_mem h) o nv
      obtain ⟨q, hq⟩ := hT.partner hc
      rcases neighbour' (hT.adj hq) with e | ⟨s', e⟩
      · have : q = p := by
          simp only [before, Prod.mk.injEq] at e
          ext <;> omega
        rw [this, Finset.pair_comm] at hq
        exact white_ne_before p s (hT.partner_unique h hq)
      · have hq' : dom q s' ∈ T := by rw [dom, e, Finset.pair_comm]; exact hq
        have g : go q [s'] = p := by
          simp only [before, white, Prod.mk.injEq] at e
          ext <;> omega
        have adv : q.1 < p.1 := by rw [← g]; cases s' <;> simp [go, dx]
        have oq : (q.1 + q.2) % 2 = 1 := by
          rw [← g] at o
          revert o
          cases s' <;> simp only [go, wd_cons, ht_cons, wd_nil, ht_nil, dx, dy] <;> omega
        have v := ih q s' oq hq' (by push_cast at hm; omega)
        obtain ⟨s'', m'⟩ := leaves fam (hT.left_mem hq') v
        have in' : dom q s'' ∈ T := by
          obtain ⟨i, u, t, e', rfl⟩ := m'
          exact hf i u s'' t e'
        obtain rfl := step_unique hT hq' in'
        exact nv (g ▸ m'.next)
  intro d hd
  rcases (mem_tilingOf fam).1 hd with ⟨p, s, ⟨i, u, t, e, rfl⟩, rfl⟩ | ⟨p, hp, o, nv, rfl⟩
  · exact hf i u s t e
  · obtain ⟨d, h⟩ := hT.partner hp
    rcases neighbour (hT.adj h) with rfl | ⟨s, rfl⟩
    · exact h
    · exact absurd (reach (p.1 + 2 * n).toNat p s o h (by omega)) nv

end

/-- The tilings of the region are the families of paths. -/
theorem count_big (n : ℕ) : count (big n) = P n := by
  have bij : Set.BijOn tilingOf (Family False n) {T | IsTiling (big n) T} := by
    refine ⟨fun π h => tilingOf_tiling h, ?_, fun T hT => exists_family hT⟩
    intro π h π' h' e
    funext i
    have f : ∀ ρ ∈ Family False n, tilingOf ρ = tilingOf π → Follows (tilingOf π) (src i) (ρ i) :=
      fun ρ hρ e u s t eu => e ▸ (mem_tilingOf hρ).2 (Or.inl ⟨_, s, ⟨i, u, t, eu, rfl⟩, rfl⟩)
    exact follows_unique (tilingOf_tiling h) _ _ _ (f π h rfl) (f π' h' e.symm)
      ((h.1 i).1.width.trans (h'.1 i).1.width.symm)
  rw [count, P, ← bij.image_eq, bij.injOn.ncard_image]

end Arche.Lessons.Tilings.Aztec
