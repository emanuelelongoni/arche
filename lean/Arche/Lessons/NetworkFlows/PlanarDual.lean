import Arche.Lessons.NetworkFlows.Heights

/-! Flows between two points on a common face of a plane map, and shortest ways through the
faces. Maximal flows and minimal cuts of networks are not used. -/

namespace Arche.Lessons.NetworkFlows.PlanarDual
open Finset Equiv Equiv.Perm Arche.Lessons.Graphs.Genus Arche.Lessons.NetworkFlows.Heights

variable {D : Type*} [Fintype D] [DecidableEq D] {σ α : Perm D} {ε : D} {c : D → ℝ}

/-- A flow from the vertex `s` of `ε` to the vertex `t` of `αε`. -/
structure Flow (σ α : Perm D) (ε : D) (c g : D → ℝ) : Prop where
  odd : ∀ d, g (α d) = -g d
  zero : g ε = 0
  bound : ∀ d, d ≠ ε → d ≠ α ε → g d ≤ c d
  balance : ∀ x : Cyc σ, x ≠ cyc σ ε → x ≠ cyc σ (α ε) → at' g x = 0

/-- The value: the sum over the darts at `s`. -/
noncomputable def value (σ : Perm D) (ε : D) (g : D → ℝ) : ℝ := at' g (cyc σ ε)

/-- The darts `d₁, …, dₖ` form a way from the face `u` to the face `w`: they are different from `ε`
and `αε`, `F(αd₁) = u`, `F(dᵢ) = F(αdᵢ₊₁)` and `F(dₖ) = w`; the empty sequence is a way if `u = w`. -/
def Way (σ α : Perm D) (ε : D) : List D → Cyc (σ * α) → Cyc (σ * α) → Prop
  | [], u, w => u = w
  | d :: l, u, w => d ≠ ε ∧ d ≠ α ε ∧ face σ α (α d) = u ∧ Way σ α ε l (face σ α d) w

/-- The length `c(d₁) + ⋯ + c(dₖ)`. -/
def length (c : D → ℝ) (l : List D) : ℝ := (l.map c).sum

lemma at_sub (g : D → ℝ) (v : ℝ) (x : Cyc σ) : at' (g - v • unit α ε) x =
    at' g x - v * ((if cyc σ ε = x then 1 else 0) - if cyc σ (α ε) = x then 1 else 0) := by
  have := (sums σ).map_sub g (v • unit α ε)
  rw [map_smul] at this
  exact (congrFun this x).trans (by
    rw [Pi.sub_apply, Pi.smul_apply, sums_unit, smul_eq_mul]; rfl)

omit [Fintype D] [DecidableEq D] in
/-- The differences of heights along a way add up. -/
lemma telescope (p : Cyc (σ * α) → ℝ) {l : List D} {u w : Cyc (σ * α)} (h : Way σ α ε l u w) :
    p w - p u = length (delta σ α p) l := by
  induction l generalizing u with
  | nil => obtain rfl : u = w := h; simp [length]
  | cons d l ih =>
    obtain ⟨-, -, rfl, h⟩ := h
    have := ih h
    simp only [length, List.map_cons, List.sum_cons] at this ⊢
    rw [← this]
    change _ = p (face σ α d) - p (face σ α (α d)) + _
    ring

/-- Step 2. Sending the value back along `ε` gives a circulation, which is a difference of heights. -/
theorem weak (M : PlaneMap σ α) (st : cyc σ ε ≠ cyc σ (α ε)) {g : D → ℝ} (hg : Flow σ α ε c g)
    {l : List D} (hl : Way σ α ε l (face σ α ε) (face σ α (α ε))) : value σ ε g ≤ length c l := by
  set v := value σ ε g with hv
  -- The sum over the darts at `t` is `-v`.
  have all : ∑ d, g d = 0 := by
    have flip : ∑ d, g (α d) = ∑ d, g d := Equiv.sum_comp α g
    simp only [hg.odd, sum_neg_distrib] at flip
    linarith
  have atT : at' g (cyc σ (α ε)) = -v := by
    have parts : ∑ x : Cyc σ, at' g x = 0 := (sum_fiberwise univ (cyc σ) g).trans all
    rw [← sum_subset (subset_univ {cyc σ ε, cyc σ (α ε)}) fun x _ hx => by
      simp only [mem_insert, mem_singleton, not_or] at hx
      exact hg.balance x hx.1 hx.2, sum_pair st] at parts
    change v + _ = 0 at parts
    linarith
  let h := g - v • unit α ε
  have circ : Circulation σ α h := by
    constructor
    · intro d
      change g (α d) - v * unit α ε (α d) = -(g d - v * unit α ε d)
      rw [hg.odd, unit_odd M.square ε d]
      ring
    · intro x
      rw [at_sub]
      by_cases a : x = cyc σ ε
      · subst a; simp only [st.symm, ite_true, ite_false]; rw [← value, ← hv]; ring
      · by_cases b : x = cyc σ (α ε)
        · subst b; simp only [st, ite_true, ite_false, atT]; ring
        · rw [hg.balance x a b]; simp [Ne.symm a, Ne.symm b]
  obtain ⟨p, hp⟩ := (heights M h).mp circ
  have atE : delta σ α p ε = -v := by
    rw [hp]
    simp [h, unit, hg.zero, (M.free ε).symm]
  have first : v = p (face σ α (α ε)) - p (face σ α ε) := by
    change p _ - p _ = -v at atE
    linarith
  rw [first, telescope p hl, hp]
  -- On the darts of the way `h` is `g`, which is at most `c`.
  clear first
  generalize face σ α ε = u, face σ α (α ε) = w at hl
  induction l generalizing u with
  | nil => rfl
  | cons d l ih =>
    obtain ⟨n₁, n₂, -, hl⟩ := hl
    have := ih _ hl
    have e : h d = g d := by simp [h, unit, n₁, n₂]
    have := hg.bound d n₁ n₂
    simp only [length, List.map_cons, List.sum_cons] at *
    linarith

omit [Fintype D] [DecidableEq D] in
/-- A way can be continued across one more dart. -/
lemma extend {l : List D} {u : Cyc (σ * α)} {d : D} (h : Way σ α ε l u (face σ α (α d)))
    (n₁ : d ≠ ε) (n₂ : d ≠ α ε) : Way σ α ε (l ++ [d]) u (face σ α d) := by
  induction l generalizing u with
  | nil => exact ⟨n₁, n₂, Eq.symm h, rfl⟩
  | cons e l ih => exact ⟨h.1, h.2.1, h.2.2.1, ih h.2.2.2⟩

/-- Step 3. Every face can be reached from `F(ε)`. -/
theorem reach (M : PlaneMap σ α) (st : cyc σ ε ≠ cyc σ (α ε)) (u : Cyc (σ * α)) :
    ∃ l, Way σ α ε l (face σ α ε) u := by
  classical
  let p : Cyc (σ * α) → ℝ := fun u => if ∃ l, Way σ α ε l (face σ α ε) u then 1 else 0
  have circ := delta_circulation (σ := σ) M.square p
  have away (d : D) (n₁ : d ≠ ε) (n₂ : d ≠ α ε) : delta σ α p d = 0 := by
    have iff : (∃ l, Way σ α ε l (face σ α ε) (face σ α d)) ↔
        ∃ l, Way σ α ε l (face σ α ε) (face σ α (α d)) := by
      constructor
      · rintro ⟨l, h⟩
        refine ⟨l ++ [α d], extend (by rwa [invol M.square]) ?_ (α.injective.ne n₁)⟩
        exact fun e => n₂ (by rw [← e, invol M.square])
      · rintro ⟨l, h⟩
        exact ⟨l ++ [d], extend h n₁ n₂⟩
    change p _ - p _ = 0
    simp only [p, iff, sub_self]
  have atE : delta σ α p ε = 0 := by
    have h := circ.2 (cyc σ ε)
    unfold at' at h
    rwa [sum_eq_single_of_mem ε (by simp)] at h
    intro d hd ne
    exact away d ne fun e => st (by rw [← e]; exact (mem_filter.mp hd).2.symm)
  have zero : delta σ α p = 0 := by
    ext d
    by_cases n₁ : d = ε
    · rw [n₁, atE]; rfl
    by_cases n₂ : d = α ε
    · rw [n₂, circ.1, atE, neg_zero]; rfl
    exact away d n₁ n₂
  have one : p (face σ α ε) = 1 := ite_eq_left ⟨[], rfl⟩
  by_contra no
  have : p u = 0 := ite_eq_right no
  rw [delta_zero M.square M.connected zero u (face σ α ε), one] at this
  exact one_ne_zero this

/-- A way that visits no face twice. -/
def Simple (σ α : Perm D) (l : List D) (u : Cyc (σ * α)) : Prop := (u :: l.map (face σ α)).Nodup

omit [Fintype D] [DecidableEq D] in
/-- Begin a way later, at a face `u` that it visits. -/
lemma later (hc : ∀ d, d ≠ ε → d ≠ α ε → 0 ≤ c d) {l : List D} {a u w : Cyc (σ * α)}
    (h : Way σ α ε l a w) (s : Simple σ α l a) (hu : u ∈ a :: l.map (face σ α)) :
    ∃ l', Way σ α ε l' u w ∧ Simple σ α l' u ∧ length c l' ≤ length c l := by
  induction l generalizing a with
  | nil =>
    obtain rfl : u = a := by simpa using hu
    exact ⟨[], h, s, le_rfl⟩
  | cons d l ih =>
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨d :: l, h, s, le_rfl⟩
    · obtain ⟨l', h', s', le⟩ := ih h.2.2.2 (List.nodup_cons.mp s).2 hu
      have := hc d h.1 h.2.1
      refine ⟨l', h', s', le.trans ?_⟩
      simp only [length, List.map_cons, List.sum_cons]
      linarith

omit [Fintype D] [DecidableEq D] in
/-- Leaving out the parts between two visits of a face makes a way simple and not longer. -/
lemma simplify (hc : ∀ d, d ≠ ε → d ≠ α ε → 0 ≤ c d) {l : List D} {u w : Cyc (σ * α)}
    (h : Way σ α ε l u w) :
    ∃ l', Way σ α ε l' u w ∧ Simple σ α l' u ∧ length c l' ≤ length c l := by
  induction l generalizing u with
  | nil => exact ⟨[], h, by simp [Simple], le_rfl⟩
  | cons d l ih =>
    obtain ⟨n₁, n₂, e, h⟩ := h
    obtain ⟨l', h', s', le⟩ := ih h
    have pos := hc d n₁ n₂
    have more : length c (d :: l) = c d + length c l := by simp [length]
    by_cases visit : u ∈ face σ α d :: l'.map (face σ α)
    · obtain ⟨l'', h'', s'', le'⟩ := later hc h' s' visit
      exact ⟨l'', h'', s'', by linarith⟩
    · refine ⟨d :: l', ⟨n₁, n₂, e, h'⟩, List.nodup_cons.mpr ⟨visit, s'⟩, ?_⟩
      have : length c (d :: l') = c d + length c l' := by simp [length]
      linarith

/-- There is a shortest way to each face, since there are finitely many simple ways. -/
lemma shortest (M : PlaneMap σ α) (st : cyc σ ε ≠ cyc σ (α ε))
    (hc : ∀ d, d ≠ ε → d ≠ α ε → 0 ≤ c d) (u : Cyc (σ * α)) :
    ∃ l, Way σ α ε l (face σ α ε) u ∧
      ∀ l', Way σ α ε l' (face σ α ε) u → length c l ≤ length c l' := by
  let W := {l | Way σ α ε l (face σ α ε) u ∧ Simple σ α l (face σ α ε)}
  have fin : W.Finite := by
    refine (List.finite_length_le D (Fintype.card D)).subset fun l hl => ?_
    exact List.Nodup.length_le_card (List.Nodup.of_map _ (List.nodup_cons.mp hl.2).2)
  obtain ⟨l₀, h₀⟩ := reach M st u
  obtain ⟨l₁, h₁, s₁, -⟩ := simplify hc h₀
  obtain ⟨l, hl, least⟩ := fin.exists_minimalFor (length c) W ⟨l₁, h₁, s₁⟩
  refine ⟨l, hl.1, fun l' h' => ?_⟩
  obtain ⟨l'', h'', s'', le⟩ := simplify hc h'
  rcases le_total (length c l) (length c l'') with k | k
  · exact k.trans le
  · exact (least ⟨h'', s''⟩ k).trans le

/-- comb.flows.dual.proof. There are a flow with the largest value and a way with the smallest
length, and these two numbers are equal. -/
theorem planarDual (M : PlaneMap σ α) (st : cyc σ ε ≠ cyc σ (α ε))
    (hc : ∀ d, d ≠ ε → d ≠ α ε → 0 ≤ c d) :
    ∃ g l, Flow σ α ε c g ∧ Way σ α ε l (face σ α ε) (face σ α (α ε)) ∧
      value σ ε g = length c l ∧
      (∀ g', Flow σ α ε c g' → value σ ε g' ≤ value σ ε g) ∧
      ∀ l', Way σ α ε l' (face σ α ε) (face σ α (α ε)) → length c l ≤ length c l' := by
  -- Step 4: the heights are the distances from `F(ε)`.
  choose way isWay least using shortest M st hc
  let p : Cyc (σ * α) → ℝ := fun u => length c (way u)
  have p0 : p (face σ α ε) = 0 := by
    refine le_antisymm (least _ [] rfl) ?_
    have nonneg {l : List D} {u w} (h : Way σ α ε l u w) : 0 ≤ length c l := by
      induction l generalizing u with
      | nil => simp [length]
      | cons d l ih =>
        have := ih h.2.2.2
        have := hc d h.1 h.2.1
        simp only [length, List.map_cons, List.sum_cons] at *
        linarith
    exact nonneg (isWay _)
  have rise (d : D) (n₁ : d ≠ ε) (n₂ : d ≠ α ε) : delta σ α p d ≤ c d := by
    have := least _ _ (extend (isWay (face σ α (α d))) n₁ n₂)
    have e : length c (way (face σ α (α d)) ++ [d]) = p (face σ α (α d)) + c d := by
      simp [length, p]
    change p _ - p _ ≤ _
    change p (face σ α d) ≤ _ at this
    linarith
  have circ := delta_circulation (σ := σ) M.square p
  let g := delta σ α p - (delta σ α p ε) • unit α ε
  have flow : Flow σ α ε c g := by
    constructor
    · intro d
      change delta σ α p (α d) - _ * unit α ε (α d) = -(delta σ α p d - _ * unit α ε d)
      rw [circ.1, unit_odd M.square ε d]
      ring
    · simp [g, unit, (M.free ε).symm]
    · intro d n₁ n₂
      have : g d = delta σ α p d := by simp [g, unit, n₁, n₂]
      exact this ▸ rise d n₁ n₂
    · intro x h₁ h₂
      rw [at_sub, circ.2]
      simp [h₁.symm, h₂.symm]
  have val : value σ ε g = length c (way (face σ α (α ε))) := by
    unfold value
    rw [at_sub, circ.2]
    simp only [st.symm, ite_true, ite_false]
    change 0 - (p _ - p _) * (1 - 0) = p _
    rw [p0]
    ring
  -- Step 5.
  exact ⟨g, way _, flow, isWay _, val, fun g' h' => val ▸ weak M st h' (isWay _), least _⟩

end Arche.Lessons.NetworkFlows.PlanarDual
