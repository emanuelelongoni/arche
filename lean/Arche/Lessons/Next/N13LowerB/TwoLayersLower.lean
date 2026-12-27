import Arche.Lessons.LowerBounds.WideCircuit

/-! A wide circuit of depth at most `2` for the parity of `n ≥ 2` bits has at least
`2^(n-1) + 1` gates. -/

namespace Arche.Lessons.Next.N13LowerB.TwoLayersLower

open Finset Arche.Lessons.LowerBounds.WideCircuit

variable {n m : ℕ}

/-- The function changes its value if any one variable is changed. -/
def Alternating (h : Cube n → Bool) : Prop := ∀ x i, h (Function.update x i (!x i)) = !h x

theorem alternating_parity : Alternating (parity n) := by
  intro x i
  have key : ∀ z : Cube n, z i = false → ones (Function.update z i true) = ones z + 1 := by
    intro z hz
    unfold ones
    have : (univ.filter fun j => Function.update z i true j = true) =
        insert i (univ.filter fun j => z j = true) := by
      ext j
      by_cases hj : j = i <;> simp [hj, Function.update_apply]
    rw [this, Finset.card_insert_of_notMem (by simp [hz])]
  unfold parity
  cases hx : x i
  · rw [Bool.not_false, key x hx]
    by_cases h : Odd (ones x) <;> simp [h, Nat.odd_add_one]
  · have := key (Function.update x i false) (by simp)
    rw [Function.update_idem, show Function.update x i true = x by rw [← hx]; simp] at this
    rw [Bool.not_true, this]
    by_cases h : Odd (ones (Function.update x i false)) <;> simp [h, Nat.odd_add_one]

/-- Such a function has the value `1` for exactly `2^(n-1)` inputs. -/
theorem card_alternating (hn : 1 ≤ n) {h : Cube n → Bool} (ha : Alternating h) :
    (univ.filter fun x => h x = true).card = 2 ^ (n - 1) := by
  let i : Fin n := ⟨0, hn⟩
  have e : (univ.filter fun x => h x = true).card = (univ.filter fun x => ¬ h x = true).card := by
    refine Finset.card_bij' (fun x _ => Function.update x i (!x i))
      (fun x _ => Function.update x i (!x i)) ?_ ?_ ?_ ?_
    · intro x hx; simpa [ha x i] using hx
    · intro x hx; simpa [ha x i] using hx
    · intro x _; simp
    · intro x _; simp
  have t := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Cube n)))
    (fun x => h x = true)
  rw [← e, card_univ, show Fintype.card (Cube n) = 2 ^ n by simp [Cube]] at t
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_succ] at t
  simp only [Nat.add_sub_cancel]
  omega

/-! ### Entries of a small depth -/

/-- A constant or a literal. -/
def Simple (g : Cube n → Bool) : Prop :=
  (∃ b, ∀ x, g x = b) ∨ ∃ i b, ∀ x, g x = xor (x i) b

theorem Simple.not {g : Cube n → Bool} (h : Simple g) : Simple fun x => !g x := by
  rcases h with ⟨b, h⟩ | ⟨i, b, h⟩
  · exact .inl ⟨!b, fun x => by simp [h]⟩
  · exact .inr ⟨i, !b, fun x => by simp [h]⟩

/-- Which entries are gates. -/
def IsGate : {m : ℕ} → Wide n m → Fin m → Prop
  | _, .nil => fun i => i.elim0
  | _, .snoc c e => Fin.snoc (α := fun _ => Prop) (IsGate c) (e.gates = 1)

@[simp] theorem isGate_last (c : Wide n m) (e : Entry n m) :
    IsGate (c.snoc e) (Fin.last m) ↔ e.gates = 1 := by simp [IsGate]

@[simp] theorem isGate_castSucc (c : Wide n m) (e : Entry n m) (i : Fin m) :
    IsGate (c.snoc e) i.castSucc ↔ IsGate c i := by simp [IsGate]

open Classical in
theorem card_gates (c : Wide n m) : (univ.filter (IsGate c)).card = c.size := by
  induction c with
  | nil => rfl
  | @snoc m c e ih =>
    rw [Fin.univ_castSuccEmb, Finset.filter_cons]
    have h : ((univ.map Fin.castSuccEmb).filter (IsGate (c.snoc e))).card = c.size := by
      rw [← ih, Finset.filter_map, Finset.card_map]
      congr 1
      ext i
      exact Finset.mem_filter.trans (by simp)
    rw [Wide.size]
    split_ifs with hg
    · rw [Finset.card_cons, h, (isGate_last c e).1 hg]
    · have : e.gates = 0 := by
        rw [isGate_last] at hg
        cases e <;> simp_all [Entry.gates]
      rw [h, this, Nat.add_zero]

/-- Up to negations each entry is a constant or a variable, or a gate of the same depth. -/
theorem up_to_neg (c : Wide n m) (i : Fin m) :
    Simple (fun x => c.val x i) ∨
      ∃ j b, IsGate c j ∧ c.depths j = c.depths i ∧ ∀ x, c.val x i = xor (c.val x j) b := by
  induction c with
  | nil => exact i.elim0
  | @snoc m c e ih =>
    have lift : ∀ u : Fin m, (∃ j b, IsGate c j ∧ c.depths j = c.depths u ∧
        ∀ x, c.val x u = xor (c.val x j) b) → ∃ j b, IsGate (c.snoc e) j ∧
          (c.snoc e).depths j = c.depths u ∧ ∀ x, c.val x u = xor ((c.snoc e).val x j) b := by
      rintro u ⟨j, b, h1, h2, h3⟩
      exact ⟨j.castSucc, b, by simpa using h1, by simpa using h2, fun x => by simpa using h3 x⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [val_snoc_last, depths_snoc_last]
      cases e with
      | var j => exact .inl (.inr ⟨j, false, fun x => by simp [Entry.val]⟩)
      | const b => exact .inl (.inl ⟨b, fun _ => rfl⟩)
      | neg u =>
        rcases ih u with h | h
        · exact .inl h.not
        · obtain ⟨j, b, h1, h2, h3⟩ := lift u h
          exact .inr ⟨j, !b, h1, h2, fun x => by simp [Entry.val, h3 x]⟩
      | conj U => exact .inr ⟨Fin.last m, false, by simp [Entry.gates], by simp, by simp⟩
      | disj U => exact .inr ⟨Fin.last m, false, by simp [Entry.gates], by simp, by simp⟩
    · simp only [val_snoc_castSucc, depths_snoc_castSucc]
      exact (ih i).imp_right (lift i)

/-- A gate is a conjunction or a disjunction of entries of a smaller depth. -/
theorem gate (c : Wide n m) (j : Fin m) (hj : IsGate c j) :
    1 ≤ c.depths j ∧ ∃ U : Finset (Fin m), (∀ u ∈ U, c.depths u + 1 ≤ c.depths j) ∧
      ((∀ x, c.val x j = decide (∀ u ∈ U, c.val x u = true)) ∨
        ∀ x, c.val x j = decide (∃ u ∈ U, c.val x u = true)) := by
  induction c with
  | nil => exact j.elim0
  | @snoc m c e ih =>
    refine Fin.lastCases ?_ (fun j => ?_) j hj
    · intro hj
      cases e with
      | var j => simp [Entry.gates] at hj
      | const b => simp [Entry.gates] at hj
      | neg u => simp [Entry.gates] at hj
      | conj U =>
        refine ⟨by simp [Entry.depth], U.map Fin.castSuccEmb, ?_, .inl fun x => by
          simp [Entry.val]⟩
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
        simpa [Entry.depth] using Finset.le_sup (f := c.depths) hw
      | disj U =>
        refine ⟨by simp [Entry.depth], U.map Fin.castSuccEmb, ?_, .inr fun x => by
          simp [Entry.val]⟩
        intro u hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
        simpa [Entry.depth] using Finset.le_sup (f := c.depths) hw
    · intro hj
      obtain ⟨h1, U, h2, h3⟩ := ih j (by simpa using hj)
      refine ⟨by simpa using h1, U.map Fin.castSuccEmb, ?_, by simpa using h3⟩
      intro u hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hu
      simpa using h2 w hw

theorem simple_of_depth_zero (c : Wide n m) (i : Fin m) (hi : c.depths i = 0) :
    Simple fun x => c.val x i := by
  rcases up_to_neg c i with h | ⟨j, b, hj, hd, -⟩
  · exact h
  · have := (gate c j hj).1
    omega

/-! ### Step 1: the parity or its negation is a disjunction -/

/-- `v` is the function of the entry `u` or, if `b` is `1`, its negation. -/
def part (c : Wide n m) (b : Bool) (u : Fin m) (x : Cube n) : Bool := xor (c.val x u) b

theorem exists_ne (hn : 2 ≤ n) (j : Fin n) : ∃ k, k ≠ j := by
  by_cases hj : j = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, by rw [hj]; simp⟩
  · exact ⟨_, Ne.symm hj⟩

/-- A constant or a literal does not change its value if a suitable variable is changed. -/
theorem Simple.blind (hn : 2 ≤ n) {g : Cube n → Bool} (h : Simple g) :
    ∃ i, ∀ x b, g (Function.update x i b) = g x := by
  rcases h with ⟨b, h⟩ | ⟨j, b, h⟩
  · exact ⟨⟨0, by omega⟩, fun x _ => by rw [h, h]⟩
  · obtain ⟨k, hk⟩ := exists_ne hn j
    exact ⟨k, fun x _ => by rw [h, h, Function.update_of_ne hk.symm]⟩

theorem not_simple (hn : 2 ≤ n) {h : Cube n → Bool} (ha : Alternating h) : ¬ Simple h := by
  intro hs
  obtain ⟨i, hi⟩ := hs.blind hn
  have := ha (fun _ => false) i
  rw [hi] at this
  simp at this

theorem step1 (hn : 2 ≤ n) (c : Wide n (m + 1)) (hc : c.Computes (parity n)) (hd : c.depth ≤ 2) :
    ∃ (j : Fin (m + 1)) (h : Cube n → Bool) (U : Finset (Fin (m + 1))) (b : Bool), IsGate c j ∧
      Alternating h ∧ (∀ u ∈ U, c.depths u ≤ 1 ∧ c.depths u < c.depths j) ∧
      ∀ x, h x = true ↔ ∃ u ∈ U, part c b u x = true := by
  have hp : (fun x => c.val x (Fin.last m)) = parity n := funext hc
  rcases up_to_neg c (Fin.last m) with hs | ⟨j, b, hj, -, hv⟩
  · rw [hp] at hs
    exact absurd hs (not_simple hn alternating_parity)
  · have hv' : ∀ x, c.val x j = xor (parity n x) b := fun x => by
      rw [← hc x, hv x]; simp
    have a0 : Alternating fun x => c.val x j := fun x i => by
      simp only [hv', alternating_parity x i, Bool.not_xor]
    have a1 : Alternating fun x => !c.val x j := fun x i => by
      have := a0 x i; dsimp only at this ⊢; rw [this]
    obtain ⟨-, U, hU, h | h⟩ := gate c j hj
    · refine ⟨j, _, U, true, hj, a1, fun u hu => ?_, fun x => by simp [h, part]⟩
      have := hU u hu; have := (depth_le_iff c 2).1 hd j; omega
    · refine ⟨j, _, U, false, hj, a0, fun u hu => ?_, fun x => by simp [h, part]⟩
      have := hU u hu; have := (depth_le_iff c 2).1 hd j; omega

/-! ### Step 2: each part is `1` at one input at most -/

/-- A disjunction of constants and literals below `h` is never `1`: another variable is free. -/
theorem no_disjunction (hn : 2 ≤ n) {h : Cube n → Bool} (ha : Alternating h) {ι : Type}
    (U : Finset ι) (g : ι → Cube n → Bool) (hg : ∀ u ∈ U, Simple (g u)) {v : Cube n → Bool}
    (hv : ∀ x, v x = true ↔ ∃ u ∈ U, g u x = true) (hvh : ∀ x, v x = true → h x = true)
    (x : Cube n) : ¬ v x = true := by
  intro hx
  obtain ⟨u, hu, e⟩ := (hv x).1 hx
  obtain ⟨i, hi⟩ := (hg u hu).blind hn
  have h1 := hvh _ ((hv (Function.update x i (!x i))).2 ⟨u, hu, by rw [hi, e]⟩)
  rw [ha, hvh x hx] at h1
  simp at h1

/-- In a conjunction of constants and literals below `h` that is not `0` all variables occur. -/
theorem conjunction {h : Cube n → Bool} (ha : Alternating h) {ι : Type}
    (U : Finset ι) (g : ι → Cube n → Bool) (hg : ∀ u ∈ U, Simple (g u)) {v : Cube n → Bool}
    (hv : ∀ x, v x = true ↔ ∀ u ∈ U, g u x = true) (hvh : ∀ x, v x = true → h x = true)
    {x y : Cube n} (hx : v x = true) (hy : v y = true) : x = y := by
  -- the variable `i` occurs in the conjunction
  have occurs : ∀ i, ∃ u ∈ U, ∃ b, ∀ z, g u z = xor (z i) b := by
    intro i
    by_contra! no
    have h1 : v (Function.update x i (!x i)) = true := by
      refine (hv _).2 fun u hu => ?_
      rw [← (hv x).1 hx u hu]
      rcases hg u hu with ⟨b, h⟩ | ⟨j, b, h⟩
      · rw [h, h]
      · have : j ≠ i := by
          rintro rfl
          obtain ⟨z, hz⟩ := no u hu b
          exact hz (h z)
        rw [h, h, Function.update_of_ne this]
    have h2 := hvh _ h1
    rw [ha, hvh x hx] at h2
    simp at h2
  funext i
  obtain ⟨u, hu, b, hb⟩ := occurs i
  have h1 := (hv x).1 hx u hu
  have h2 := (hv y).1 hy u hu
  rw [hb] at h1 h2
  revert h1 h2
  cases x i <;> cases y i <;> cases b <;> simp

theorem step2 (hn : 2 ≤ n) {h : Cube n → Bool} (ha : Alternating h) (c : Wide n m) (b : Bool)
    (u : Fin m) (hu : c.depths u ≤ 1) (hvh : ∀ x, part c b u x = true → h x = true) :
    (∀ x, ¬ part c b u x = true) ∨
      ((∀ x y, part c b u x = true → part c b u y = true → x = y) ∧
        ∃ j b', IsGate c j ∧ c.depths j = c.depths u ∧ ∀ x, part c b u x = xor (c.val x j) b') := by
  rcases up_to_neg c u with hs | ⟨j, b₀, hj, hd, hv⟩
  · -- a constant or a literal
    left
    refine no_disjunction hn ha {()} (fun _ => part c b u) (fun _ _ => ?_) (by simp) hvh
    cases b
    · rw [show part c false u = fun x => c.val x u from funext fun x => by simp [part]]
      exact hs
    · rw [show part c true u = fun x => !c.val x u from funext fun x => by simp [part]]
      exact hs.not
  · have hp : ∀ x, part c b u x = xor (c.val x j) (xor b₀ b) := fun x => by
      rw [part, hv x, Bool.xor_assoc]
    obtain ⟨-, U, hU, hg⟩ := gate c j hj
    have hs : ∀ w ∈ U, Simple fun x => c.val x w := fun w hw =>
      simple_of_depth_zero c w (by have := hU w hw; omega)
    have hs' : ∀ w ∈ U, Simple fun x => !c.val x w := fun w hw => (hs w hw).not
    refine or_iff_not_imp_left.2 fun hne => ⟨?_, j, _, hj, hd, hp⟩
    -- up to the sign the gate is a conjunction or a disjunction of literals and constants
    cases hb : xor b₀ b <;> rcases hg with hg | hg
    · exact fun x y => conjunction ha U _ hs (fun x => by simp [hp, hb, hg]) hvh
    · exact absurd (no_disjunction hn ha U _ hs (fun x => by simp [hp, hb, hg]) hvh) hne
    · exact absurd (no_disjunction hn ha U _ hs' (fun x => by simp [hp, hb, hg]) hvh) hne
    · exact fun x y => conjunction ha U _ hs' (fun x => by simp [hp, hb, hg]) hvh

/-! ### Step 3: the count -/

theorem lower (hn : 2 ≤ n) (c : Wide n (m + 1)) (hc : c.Computes (parity n)) (hd : c.depth ≤ 2) :
    2 ^ (n - 1) + 1 ≤ c.size := by
  classical
  obtain ⟨last, h, U, b, hl, ha, hU, hh⟩ := step1 hn c hc hd
  -- for each input with `h = 1` a gate of a smaller depth
  have ex : ∀ x, h x = true → ∃ j b', IsGate c j ∧ c.depths j < c.depths last ∧
      xor (c.val x j) b' = true ∧ (∀ y, xor (c.val y j) b' = true → h y = true) ∧
      ∀ y, xor (c.val y j) b' = true → x = y := by
    intro x hx
    obtain ⟨u, hu, hux⟩ := (hh x).1 hx
    have below : ∀ y, part c b u y = true → h y = true := fun y hy => (hh y).2 ⟨u, hu, hy⟩
    rcases step2 hn ha c b u (hU u hu).1 below with h0 | ⟨one, j, b', hj, hdj, hv⟩
    · exact absurd hux (h0 x)
    · refine ⟨j, b', hj, hdj ▸ (hU u hu).2, hv x ▸ hux, fun y hy => below y (by rw [hv]; exact hy),
        fun y hy => one x y hux (by rw [hv]; exact hy)⟩
  choose! f s hf1 hf2 hf3 hf4 hf5 using ex
  have inj : Set.InjOn f (univ.filter fun x => h x = true : Finset (Cube n)) := by
    intro x hx y hy e
    have hx' : h x = true := by simpa using hx
    have hy' : h y = true := by simpa using hy
    by_cases hs : s x = s y
    · exact hf5 x hx' y (by rw [e, hs]; exact hf3 y hy')
    · -- the two parts are negations of each other, so `h` would be constant
      exfalso
      have all : ∀ z, h z = true := fun z => by
        by_cases hz : xor (c.val z (f x)) (s x) = true
        · exact hf4 x hx' z hz
        · refine hf4 y hy' z ?_
          rw [← e]
          revert hz hs
          cases c.val z (f x) <;> cases s x <;> cases s y <;> simp
      have := ha x ⟨0, by omega⟩
      rw [all, all] at this
      simp at this
  rw [← card_alternating (by omega) ha, ← card_gates c, ← Finset.card_image_of_injOn inj,
    ← Finset.card_insert_of_notMem (a := last)]
  · refine Finset.card_le_card fun j hj => ?_
    rcases Finset.mem_insert.1 hj with rfl | hj
    · simpa using hl
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
      simpa using hf1 x (by simpa using hx)
  · intro hj
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hj
    have := hf2 x (by simpa using hx)
    rw [e] at this
    omega

end Arche.Lessons.Next.N13LowerB.TwoLayersLower
