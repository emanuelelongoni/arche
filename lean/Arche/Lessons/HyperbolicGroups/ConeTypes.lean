import Arche.Lessons.HyperbolicGroups.Words

/-! `grp.hyperbolic.cone-types`: a hyperbolic group has finitely many cone types. -/

namespace Arche.Lessons.HyperbolicGroups.ConeTypes

open Arche.Lessons.HyperbolicGroups Words

variable {G I : Type*} [Group G] (S : Group.Generators G I)

/-- The cone type `τ(g)`. -/
def cone (g : G) : Set G := {h | S.wordLength (g * h) = S.wordLength g + S.wordLength h}

/-- `N(g)`: the near points `gv` that are nearer to `e` than `g`. -/
def near (δ : ℝ) (g : G) : Set G :=
  {v | (S.wordLength v : ℝ) ≤ 2 * δ + 1 ∧ S.wordLength (g * v) < S.wordLength g}

lemma one_mem (g : G) : (1 : G) ∈ cone S g := by simp [cone]

/-- Beginnings of an element of the cone type lie in it. -/
lemma prefix_mem {g x y : G} (h : x * y ∈ cone S g)
    (l : S.wordLength (x * y) = S.wordLength x + S.wordLength y) :
    x ∈ cone S g ∧ y ∈ cone S (g * x) := by
  have a : S.wordLength (g * (x * y)) = _ := h
  have b := S.wordLength_mul_le (g * x) y
  have c := S.wordLength_mul_le g x
  rw [mul_assoc] at b
  have d : S.wordLength (g * x) = S.wordLength g + S.wordLength x := by omega
  exact ⟨d, by change S.wordLength (g * x * y) = _; rw [mul_assoc]; omega⟩

/-- Step 1, one inclusion, by induction on the length. -/
lemma inclusion {δ : ℝ} (hyp : Hyp (WordSpace S) δ) {g g' : G} (e : near S δ g = near S δ g')
    (n : ℕ) : ∀ k, S.wordLength k = n → k ∈ cone S g → k ∈ cone S g' := by
  induction n with
  | zero =>
    intro k hk _
    rw [S.wordLength_eq_zero_iff.mp hk]
    exact one_mem S g'
  | succ n ih =>
    intro k hk hc
    obtain ⟨h, a, rfl, hh, ha⟩ := split S k (i := n) (by omega)
    rw [hk, Nat.add_sub_cancel_left] at ha
    have ind : S.wordLength (g' * h) = S.wordLength g' + n := by
      rw [← hh]
      exact ih h hh (prefix_mem S hc (by omega)).1
    by_contra bad
    have bad : ¬ S.wordLength (g' * (h * a)) = S.wordLength g' + S.wordLength (h * a) := bad
    have top := S.wordLength_mul_le g' (h * a)
    -- The competing end `z = g'ha` is too near to `e`.
    have back : S.wordLength (g' * h) ≤ S.wordLength (g' * (h * a)) + 1 := by
      have := S.wordLength_mul_le (g' * (h * a)) a⁻¹
      rw [S.wordLength_inv, ha] at this
      simpa [mul_assoc] using this
    have pos : 1 ≤ S.wordLength g' := by
      by_contra z
      have : g' = 1 := S.wordLength_eq_zero_iff.mp (by omega)
      subst this
      exact bad (by simp)
    -- The point `x` on a shortest path from `e` to `z`, and `v = g'⁻¹x`.
    obtain ⟨x, y, xy, hx, hy⟩ := split S (g' * (h * a)) (i := S.wordLength g' - 1) (by omega)
    have yx : x⁻¹ * (g' * (h * a)) = y := by rw [← xy]; group
    have ineq := four S hyp g' x 1 (g' * (h * a))
    rw [yx] at ineq
    simp only [mul_one, inv_one, one_mul, S.wordLength_inv, inv_mul_cancel_left] at ineq
    have small : (S.wordLength (g'⁻¹ * x) : ℝ) ≤ 2 * δ + 1 := by
      have m : max ((S.wordLength g' : ℝ) + S.wordLength y)
          ((S.wordLength x : ℝ) + S.wordLength (h * a)) ≤ S.wordLength (g' * (h * a)) + 1 := by
        apply max_le <;> norm_cast <;> omega
      linarith
    have mem : g'⁻¹ * x ∈ near S δ g := by
      rw [e]
      exact ⟨small, by rw [mul_inv_cancel_left]; omega⟩
    -- So `gv` is a shortcut for `g` too.
    have cut := S.wordLength_mul_le (g * (g'⁻¹ * x)) y
    have same : g * (g'⁻¹ * x) * y = g * (h * a) := by rw [← yx]; group
    rw [same] at cut
    have low := mem.2
    have hc : S.wordLength (g * (h * a)) = S.wordLength g + S.wordLength (h * a) := hc
    omega

/-- Step 1: `N(g)` determines `τ(g)`. -/
theorem determined {δ : ℝ} (hyp : Hyp (WordSpace S) δ) {g g' : G}
    (e : near S δ g = near S δ g') : cone S g = cone S g' :=
  Set.Subset.antisymm (fun k hk => inclusion S hyp e _ k rfl hk)
    (fun k hk => inclusion S hyp e.symm _ k rfl hk)

/-- Step 1: there are at most `2^b(2δ+1)` cone types. -/
theorem finitely_many [Finite I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    (Set.range (cone S)).Finite ∧ (Set.range (cone S)).ncard ≤ 2 ^ size S (2 * δ + 1) := by
  classical
  have fin := ball_finite S (2 * δ + 1)
  have sub : Set.range (near S δ) ⊆ 𝒫 (ball S (2 * δ + 1)) := by
    rintro _ ⟨g, rfl⟩ v hv
    exact hv.1
  let f : Set G → Set G := fun N => if h : ∃ g, near S δ g = N then cone S h.choose else ∅
  have im : Set.range (cone S) = f '' Set.range (near S δ) := by
    rw [← Set.range_comp]
    congr 1
    ext1 g
    have h : ∃ g', near S δ g' = near S δ g := ⟨g, rfl⟩
    simp only [Function.comp, f, dite_eq_left h]
    exact (determined S hyp h.choose_spec).symm
  have pf := fin.powerset
  refine ⟨im ▸ (pf.subset sub).image f, ?_⟩
  rw [im, size, ← Set.ncard_powerset _ fin]
  exact (Set.ncard_image_le (pf.subset sub)).trans (Set.ncard_le_ncard sub pf)

/-- Step 2: the cone type of `gs` in terms of the one of `g`. -/
theorem step {g s : G} (h : s ∈ cone S g) (hs : S.wordLength s = 1) : cone S (g * s) =
    {k | S.wordLength (s * k) = 1 + S.wordLength k ∧ s * k ∈ cone S g} := by
  have h : S.wordLength (g * s) = S.wordLength g + S.wordLength s := h
  ext k
  change S.wordLength (g * s * k) = _ ↔ _ ∧ S.wordLength (g * (s * k)) = _
  rw [mul_assoc]
  have a := S.wordLength_mul_le g (s * k)
  have b := S.wordLength_mul_le s k
  constructor
  · intro e
    constructor <;> omega
  · rintro ⟨c, d⟩
    omega

/-- Step 3: the second step, applied once for each letter of `u`. -/
lemma along {g g' : G} (e : cone S g = cone S g') (n : ℕ) : ∀ u, S.wordLength u = n →
    u ∈ cone S g → cone S (g * u) = cone S (g' * u) := by
  induction n with
  | zero =>
    intro u hu _
    rw [S.wordLength_eq_zero_iff.mp hu, mul_one, mul_one, e]
  | succ n ih =>
    intro u hu h
    obtain ⟨x, s, rfl, hx, hs⟩ := split S u (i := n) (by omega)
    rw [hu, Nat.add_sub_cancel_left] at hs
    obtain ⟨a, b⟩ := prefix_mem S h (by omega)
    have c := ih x hx a
    rw [← mul_assoc, ← mul_assoc, step S b hs, step S (c ▸ b) hs, c]

/-- Step 3: an infinite group has an element of infinite order. -/
theorem infinite_order [Finite I] [Infinite G] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    ∃ u : G, ¬ IsOfFinOrder u := by
  classical
  have fin := (finitely_many S hyp).1
  obtain ⟨k, hk⟩ := long S fin.toFinset.card
  obtain ⟨p, p0, pL, d⟩ := nat_word S 1 k
  rw [inv_one, one_mul] at pL d
  obtain ⟨i, hi, j, hj, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (S.wordLength k + 1)) (t := fin.toFinset) (f := fun i => cone S (p i))
    (by simpa using Nat.lt_succ_of_le hk) (fun i _ => by simp)
  wlog lt : i < j generalizing i j
  · exact this j hj i hi ne.symm e.symm (by omega)
  simp only [Finset.mem_range] at hi hj
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt lt
  have li : S.wordLength (p i) = i := by simpa [p0] using d 0 i (by omega)
  have lj : S.wordLength (p (i + l + 1)) = i + l + 1 := by
    simpa [p0] using d 0 (i + l + 1) (by omega)
  have lu : S.wordLength ((p i)⁻¹ * p (i + l + 1)) = l + 1 := d i (l + 1) (by omega)
  generalize hg : p i = g at *
  generalize hu : g⁻¹ * p (i + l + 1) = u at *
  have gu : g * u = p (i + l + 1) := by rw [← hu]; group
  have mem : u ∈ cone S g := by change S.wordLength (g * u) = _; rw [gu]; omega
  have run (m : ℕ) : cone S (g * u ^ m) = cone S g ∧
      S.wordLength (g * u ^ m) = S.wordLength g + m * S.wordLength u := by
    induction m with
    | zero => simp
    | succ m ih =>
      have um : u ∈ cone S (g * u ^ m) := ih.1 ▸ mem
      rw [pow_succ, ← mul_assoc]
      refine ⟨(along S ih.1 _ u rfl um).trans ((congrArg (cone S) gu).trans e.symm), ?_⟩
      have : S.wordLength (g * u ^ m * u) = _ := um
      rw [this, ih.2]
      ring
  refine ⟨u, fun h => ?_⟩
  obtain ⟨m, pos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have := (run m).2
  rw [hm, mul_one, lu] at this
  have : 0 < m * (l + 1) := by positivity
  omega

/-- grp.hyperbolic.cone-types.proof -/
theorem coneTypes [Finite I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    (∀ g g' : G, near S δ g = near S δ g' → cone S g = cone S g') ∧
    (Set.range (cone S)).Finite ∧ (Set.range (cone S)).ncard ≤ 2 ^ size S (2 * δ + 1) ∧
    (∀ g s : G, s ∈ cone S g → S.wordLength s = 1 →
      cone S (g * s) = {h | S.wordLength (s * h) = 1 + S.wordLength h ∧ s * h ∈ cone S g} ∧
      ∀ g', cone S g' = cone S g → cone S (g' * s) = cone S (g * s)) ∧
    (Infinite G → ∃ u : G, ¬ IsOfFinOrder u) :=
  ⟨fun _ _ => determined S hyp, (finitely_many S hyp).1, (finitely_many S hyp).2,
    fun _ _ h hs => ⟨step S h hs, fun g' e => by rw [step S h hs, step S (e ▸ h) hs, e]⟩,
    fun _ => infinite_order S hyp⟩

end Arche.Lessons.HyperbolicGroups.ConeTypes

