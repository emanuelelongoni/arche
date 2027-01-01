import Mathlib

/-! Certificate of `x.grp.free.reduced-words.13.solution`. Written in River Pilot, set up with DeepSeek V4.1 Flash (the run does not record its model); read against the text by two Opus 5.6 sessions. -/

namespace Arche.Lessons.EasyPieces.ReducedEvenLength

universe u

namespace Exercise12

/-- Maximal reduction of a word over an alphabet `α`, using classical decidable equality. -/
noncomputable def rho {α : Type u} (w : List (α × Bool)) : List (α × Bool) :=
  @FreeGroup.reduce α (Classical.decEq α) w

/-- A word `c` cancels at the junction of `u` and `v` if `u` ends with `c` and `v`
begins with `c⁻¹`. -/
def IsCancelBlock {α : Type u} (u v c : List (α × Bool)) : Prop :=
  (∃ u' : List (α × Bool), u = u' ++ c) ∧
  (∃ v' : List (α × Bool), v = FreeGroup.invRev c ++ v')

/-- `c` is a cancelling block of greatest length at the junction of `u` and `v`. -/
def IsLongestCancelBlock {α : Type u} (u v c : List (α × Bool)) : Prop :=
  IsCancelBlock u v c ∧ ∀ d, IsCancelBlock u v d → d.length ≤ c.length

/-- The counterexample word `a b a`. -/
def exU {α : Type u} (a b : α) : List (α × Bool) :=
  [(a, true), (b, true), (a, true)]

/-- The counterexample word `a⁻¹ b a`. -/
def exV {α : Type u} (a b : α) : List (α × Bool) :=
  [(a, false), (b, true), (a, true)]

/-- `rho L` is the maximal reduction of `L`, hence reduced. -/
lemma isReduced_rho {α : Type u} (L : List (α × Bool)) :
    FreeGroup.IsReduced (rho L) := by
  let _ : DecidableEq α := Classical.decEq α
  have h : (FreeGroup.mk L).toWord = rho L := FreeGroup.toWord_mk
  rw [← h]
  exact FreeGroup.isReduced_toWord

/-- The maximal reduction of `L` has the same length as `L` up to a multiple of `2`. -/
lemma length_rho_exists {α : Type u} (L : List (α × Bool)) :
    ∃ n : ℕ, L.length = (rho L).length + 2 * n := by
  let _ : DecidableEq α := Classical.decEq α
  exact FreeGroup.Red.length (FreeGroup.reduce.red (L := L))

/-- If both words have even length, their reduction has even length. -/
lemma even_length_rho_of_even {α : Type u} {u v : List (α × Bool)}
    (hu : Even u.length) (hv : Even v.length) :
    Even (rho (u ++ v)).length := by
  obtain ⟨n, hn⟩ := length_rho_exists (u ++ v)
  rw [List.length_append] at hn
  have hsum : Even (u.length + v.length) := by
    rw [Nat.even_add]
    exact ⟨fun _ => hv, fun _ => hu⟩
  rw [hn] at hsum
  have h2 : Even (2 * n) := ⟨n, by omega⟩
  exact (Nat.even_add.mp hsum).mpr h2

/-- The inverse word of a reduced word is reduced. -/
lemma isReduced_invRev_of_isReduced {α : Type u} {L : List (α × Bool)}
    (h : FreeGroup.IsReduced L) : FreeGroup.IsReduced (FreeGroup.invRev L) := by
  let _ : DecidableEq α := Classical.decEq α
  apply FreeGroup.isReduced_iff_reduce_eq.mpr
  rw [FreeGroup.reduce_invRev, h.reduce_eq]

/-- The inverse word of `a b a` is `a⁻¹ b⁻¹ a⁻¹`. -/
lemma invRev_exU {α : Type u} (a b : α) :
    FreeGroup.invRev (exU a b) = [(a, false), (b, false), (a, false)] := by
  simp [FreeGroup.invRev, exU]

/-- The inverse word of `a⁻¹ b a` is `a⁻¹ b⁻¹ a`. -/
lemma invRev_exV {α : Type u} (a b : α) :
    FreeGroup.invRev (exV a b) = [(a, false), (b, false), (a, true)] := by
  simp [FreeGroup.invRev, exV]

/-- Reducedness of `a b a` for distinct letters. -/
lemma isReduced_exU {α : Type u} {a b : α} (hab : a ≠ b) :
    FreeGroup.IsReduced (exU a b) := by
  simp [exU, FreeGroup.IsReduced, hab]

/-- Reducedness of `a⁻¹ b a` for distinct letters. -/
lemma isReduced_exV {α : Type u} {a b : α} (hab : a ≠ b) :
    FreeGroup.IsReduced (exV a b) := by
  simp [exV, FreeGroup.IsReduced, hab]

/-- Reducedness of `a b b a` for distinct letters. -/
lemma isReduced_abba {α : Type u} {a b : α} (hab : a ≠ b) :
    FreeGroup.IsReduced [(a, true), (b, true), (b, true), (a, true)] := by
  simp [FreeGroup.IsReduced, hab]

/-- `a b a` and `a⁻¹ b a` cancel exactly in the middle letter `a`. -/
lemma longest_cancel_block_ex {α : Type u} (a b : α) :
    IsLongestCancelBlock (exU a b) (exV a b) [(a, true)] := by
  constructor
  · constructor
    · refine ⟨[(a, true), (b, true)], ?_⟩
      simp [exU]
    · refine ⟨[(b, true), (a, true)], ?_⟩
      simp [exV, FreeGroup.invRev]
  · intro d hd
    rcases hd with ⟨⟨u', hu'⟩, ⟨v', hv'⟩⟩
    have hlen : u'.length + d.length = 3 := by
      have := congrArg List.length hu'
      simp [exU] at this
      omega
    have hdrop : (exU a b).drop u'.length = d := by
      rw [hu']
      exact List.drop_left
    have hk : u'.length = 0 ∨ u'.length = 1 ∨ u'.length = 2 ∨ u'.length = 3 := by omega
    rcases hk with hk | hk | hk | hk
    · have hd0 : d = exU a b := by
        rw [← hdrop, hk]
        rfl
      rw [hd0] at hv'
      simp [exV, invRev_exU] at hv'
    · have hd1 : d = [(b, true), (a, true)] := by
        rw [← hdrop, hk]
        rfl
      rw [hd1] at hv'
      simp [exV, FreeGroup.invRev] at hv'
    · show d.length ≤ 1
      omega
    · show d.length ≤ 1
      omega

/-- The reduction of `a b a a⁻¹ b a` is `a b b a`. -/
lemma rho_ex {α : Type u} {a b : α} (hab : a ≠ b) :
    rho (exU a b ++ exV a b) = [(a, true), (b, true), (b, true), (a, true)] := by
  let _ : DecidableEq α := Classical.decEq α
  have hstep : FreeGroup.Red.Step (exU a b ++ exV a b)
      [(a, true), (b, true), (b, true), (a, true)] := by
    simpa [exU, exV] using
      (FreeGroup.Red.Step.not (L₁ := [(a, true), (b, true)])
        (L₂ := [(b, true), (a, true)]) (x := a) (b := true))
  have hred : FreeGroup.Red (exU a b ++ exV a b)
      [(a, true), (b, true), (b, true), (a, true)] :=
    FreeGroup.Red.Step.to_red hstep
  rw [show rho (exU a b ++ exV a b) =
      @FreeGroup.reduce α (Classical.decEq α) (exU a b ++ exV a b) from rfl]
  rw [FreeGroup.reduce.eq_of_red hred]
  exact (FreeGroup.isReduced_iff_reduce_eq.mp (isReduced_abba hab))

/-- Counterexample data for lengths divisible by `3`. -/
lemma counterexample_ex {α : Type u} {a b : α} (hab : a ≠ b) :
    let u : List (α × Bool) := exU a b
    let v : List (α × Bool) := exV a b
    FreeGroup.IsReduced u ∧ FreeGroup.IsReduced v ∧
    u.length = 3 ∧ v.length = 3 ∧
    IsLongestCancelBlock u v [(a, true)] ∧
    rho (u ++ v) = [(a, true), (b, true), (b, true), (a, true)] ∧
    (rho (u ++ v)).length = 4 ∧
    ¬ 3 ∣ (rho (u ++ v)).length := by
  dsimp only
  refine ⟨isReduced_exU hab, isReduced_exV hab, by rfl, by rfl,
    longest_cancel_block_ex a b, rho_ex hab, ?_, ?_⟩
  · rw [rho_ex hab]
    rfl
  · rw [rho_ex hab]
    simp

end Exercise12

theorem main :
    -- Even lengths: reduced product has even length and is reduced; inverse is reduced
    -- with even length.
    (∀ (α : Type u) (u v : List (α × Bool)),
      FreeGroup.IsReduced u → FreeGroup.IsReduced v →
      Even u.length → Even v.length →
        FreeGroup.IsReduced (Exercise12.rho (u ++ v)) ∧
        Even (Exercise12.rho (u ++ v)).length ∧
        FreeGroup.IsReduced (FreeGroup.invRev u) ∧
        Even (FreeGroup.invRev u).length) ∧
    -- Inverse of every reduced word is reduced and has the same length.
    (∀ (α : Type u) (u : List (α × Bool)),
      FreeGroup.IsReduced u →
        FreeGroup.IsReduced (FreeGroup.invRev u) ∧
        (FreeGroup.invRev u).length = u.length) ∧
    -- Length divisible by 3: inverse closure still holds.
    (∀ (α : Type u) (u : List (α × Bool)),
      FreeGroup.IsReduced u → 3 ∣ u.length →
        FreeGroup.IsReduced (FreeGroup.invRev u) ∧
        3 ∣ (FreeGroup.invRev u).length) ∧
    -- Length drop under reduction is twice some natural number.
    (∀ (α : Type u) (u v : List (α × Bool)),
      FreeGroup.IsReduced u → FreeGroup.IsReduced v →
        ∃ n : ℕ, u.length + v.length =
          (Exercise12.rho (u ++ v)).length + 2 * n) ∧
    -- Counterexample for lengths divisible by 3.
    (∃ (α : Type) (a b : α),
      a ≠ b ∧
      let u : List (α × Bool) := Exercise12.exU a b
      let v : List (α × Bool) := Exercise12.exV a b
      FreeGroup.IsReduced u ∧ FreeGroup.IsReduced v ∧
      u.length = 3 ∧ v.length = 3 ∧
      Exercise12.IsLongestCancelBlock u v [(a, true)] ∧
      Exercise12.rho (u ++ v) = [(a, true), (b, true), (b, true), (a, true)] ∧
      (Exercise12.rho (u ++ v)).length = 4 ∧
      ¬ 3 ∣ (Exercise12.rho (u ++ v)).length) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α u v hu hv heu hev
    exact ⟨Exercise12.isReduced_rho (u ++ v),
      Exercise12.even_length_rho_of_even heu hev,
      Exercise12.isReduced_invRev_of_isReduced hu,
      by rw [FreeGroup.invRev_length]; exact heu⟩
  · intro α u hu
    exact ⟨Exercise12.isReduced_invRev_of_isReduced hu, FreeGroup.invRev_length⟩
  · intro α u hu h3
    exact ⟨Exercise12.isReduced_invRev_of_isReduced hu,
      by rw [FreeGroup.invRev_length]; exact h3⟩
  · intro α u v _ _
    obtain ⟨n, hn⟩ := Exercise12.length_rho_exists (u ++ v)
    exact ⟨n, by rw [List.length_append] at hn; exact hn⟩
  · exact ⟨Bool, true, false, by decide,
      Exercise12.counterexample_ex (by decide : true ≠ false)⟩

end Arche.Lessons.EasyPieces.ReducedEvenLength
