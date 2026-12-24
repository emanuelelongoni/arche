import Arche.Lessons.SurfaceWords.Blocks
import Arche.Lessons.SurfaceWords.Collect

/-! top.surfaces.normal-form.proof, Step 4 and the theorem. -/

open Arche.Lessons.SurfaceWords.Calculus Arche.Lessons.SurfaceWords.Moves
open Arche.Lessons.SurfaceWords.MovesTheorem Arche.Lessons.SurfaceWords.Blocks
open Arche.Lessons.SurfaceWords.Blocks.Block
open Arche.Lessons.SurfaceWords.Words Arche.Lessons.SurfaceWords.Words.Gluing
open FreeGroup (invRev)
namespace Arche.Lessons.SurfaceWords.NormalForm

/-! ### The list. The letters are natural numbers; `true` is the exponent 1 and `false` is -1. -/

/-- The word `aa⁻¹` of the sphere. -/
def sphere : Word ℕ := [(0, true), (0, false)]

/-- The word `a₀b₀a₀⁻¹b₀⁻¹ ⋯` with `g` blocks, where `aᵢ` is the number `2i` and `bᵢ` is `2i + 1`. -/
def handles (g : ℕ) : Word ℕ := (List.range g).flatMap fun i =>
  [(2 * i, true), (2 * i + 1, true), (2 * i, false), (2 * i + 1, false)]

/-- The word `c₀c₀c₁c₁ ⋯` with `k` blocks. -/
def crosscaps (k : ℕ) : Word ℕ := (List.range k).flatMap fun i => [(i, true), (i, true)]

variable {α : Type*}

/-! ### Step 4 -/

/-- The number of blocks `aba⁻¹b⁻¹`. -/
def number : List (Block α) → ℕ
  | [] => 0
  | raw _ :: L => number L
  | cap _ :: L => number L
  | handle _ _ :: L => number L + 1

lemma number_append (L M : List (Block α)) : number (L ++ M) = number L + number M := by
  induction L with
  | nil => simp [number]
  | cons t L ih =>
    cases t with
    | raw x => exact ih
    | cap c => exact ih
    | handle a b => simp only [List.cons_append, number, ih]; omega

lemma number_inv (L : List (Block α)) : number (Blocks.inv L) = number L := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have : Blocks.inv (t :: L) = Blocks.inv L ++ [t.inv] := by simp [Blocks.inv]
    rw [this, number_append, ih]
    cases t <;> simp [number, Block.inv]

/-- After a block `cc` there is somewhere a block `cc` followed by a block `aba⁻¹b⁻¹`. -/
lemma neighbours (M : List (Block α)) : ∀ c, raws M = 0 → number M ≠ 0 →
    ∃ U d a b V, cap c :: M = U ++ cap d :: handle a b :: V := by
  induction M with
  | nil => intro c _ h; exact absurd rfl h
  | cons t M ih =>
    intro c r h
    cases t with
    | raw x => simp [raws] at r
    | handle a b => exact ⟨[], c, a, b, M, rfl⟩
    | cap d =>
      obtain ⟨U, e, a, b, V, h⟩ := ih d r h
      exact ⟨cap c :: U, e, a, b, V, by rw [h]; rfl⟩

variable [DecidableEq α]

/-- One move of Step 4: `ccaba⁻¹b⁻¹X ∼ b⁻¹b⁻¹aaccX⁻¹`. -/
lemma move_mixed {a b c : α × Bool} {X : List (Block α)} (h : IsWord (flat (cap c :: handle a b :: X))) :
    Good (cap c :: handle a b :: X) (cap (bar b) :: cap a :: cap c :: Blocks.inv X) := by
  have ka := h.2 a.1 (by simp [flat_cons, names, Block.word])
  have kb := h.2 b.1 (by simp [flat_cons, names, Block.word])
  have kc := h.2 c.1 (by simp [flat_cons, names, Block.word])
  simp only [flat_cons, Block.word, names_append, names_cons, names_nil, bar,
    List.count_append, List.count_cons, List.count_nil, BEq.rfl, ite_true] at ka kb kc
  have ab : a.1 ≠ b.1 := by
    intro e; simp only [e, BEq.rfl, ite_true] at ka; omega
  have ac : a.1 ≠ c.1 := by
    intro e; simp only [e, BEq.rfl, ite_true] at kc; omega
  have bc : b.1 ≠ c.1 := by
    intro e; simp only [e, BEq.rfl, ite_true] at kc; omega
  constructor
  · refine (Sim.of_eq ?_).trans ((stepE a b c (flat X) ab ac bc (List.count_eq_zero.mp (by omega))
      (List.count_eq_zero.mp (by omega)) (List.count_eq_zero.mp (by omega))).trans (Sim.of_eq ?_))
    · simp [flat_cons, Block.word]
    · simp [flat_cons, Block.word, flat_inv]
  · refine isWord_of_count h fun x => ?_
    simp only [flat_cons, flat_inv, Block.word, names_append, names_cons, names_nil, names_invRev, bar,
      List.count_append, List.count_cons, List.count_nil, List.count_reverse]
    omega

/-- Step 4: beside a block `cc` all blocks `aba⁻¹b⁻¹` can be removed. -/
theorem one_kind (n : ℕ) : ∀ L : List (Block α), number L = n → raws L = 0 → IsWord (flat L) →
    (∃ c, cap c ∈ L) → ∃ M, Good L M ∧ raws M = 0 ∧ number M = 0 := by
  induction n with
  | zero => intro L n r h _; exact ⟨L, ⟨Sim.refl _, h⟩, r, n⟩
  | succ n ih =>
    rintro L hn r h ⟨c, hc⟩
    obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hc
    rw [number_append, number] at hn
    rw [raws_append, raws] at r
    have g₁ := good_rot h
    obtain ⟨U, d, a, b, V, e⟩ := neighbours (L₂ ++ L₁) c (by rw [raws_append]; omega)
      (by rw [number_append]; omega)
    rw [List.cons_append, e] at g₁
    have g := (g₁.trans (good_rot g₁.2))
    have g := g.trans (move_mixed (X := V ++ U) (by simpa using g.2) : Good (cap d :: handle a b :: V ++ U) _)
    have e₁ := congrArg raws e
    have e₂ := congrArg number e
    simp only [raws_append, raws, number_append, number] at e₁ e₂
    obtain ⟨M, hM, k⟩ := ih _ (by simp only [number, number_inv, number_append]; omega)
      (by simp only [raws, raws_inv, raws_append]; omega) g.2 ⟨a, by simp⟩
    exact ⟨M, g.trans hM, k⟩

/-! ### The names of the letters -/

omit [DecidableEq α] in
/-- Replace the letters `0, …, n - 1` by different letters `ψ 0, …, ψ (n - 1)`. -/
lemma standard (ψ : ℕ → α × Bool) (U : Word ℕ) (n : ℕ)
    (h : ((List.range n).map fun i => (ψ i).1).Nodup) (hU : ∀ x ∈ names U, x < n) :
    Sim U (U.map (ren (fun i => (ψ i).1) fun i => !(ψ i).2)) := by
  refine Sim.rename _ _ U fun i hi j hj e => ?_
  exact List.inj_on_of_nodup_map h (List.mem_range.mpr (hU i hi)) (List.mem_range.mpr (hU j hj)) e

omit [DecidableEq α] in
lemma all_caps {L : List (Block α)} (r : raws L = 0) (n : number L = 0) :
    ∃ cs : List (α × Bool), L = cs.map cap := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons t L ih =>
    cases t with
    | raw x => simp [raws] at r
    | handle a b => simp [number] at n
    | cap c => obtain ⟨cs, rfl⟩ := ih r n; exact ⟨c :: cs, rfl⟩

omit [DecidableEq α] in
lemma all_handles {L : List (Block α)} (r : raws L = 0) (n : ∀ c, cap c ∉ L) :
    ∃ ps : List ((α × Bool) × (α × Bool)), L = ps.map fun p => handle p.1 p.2 := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons t L ih =>
    cases t with
    | raw x => simp [raws] at r
    | cap c => exact absurd List.mem_cons_self (n c)
    | handle a b =>
      obtain ⟨ps, rfl⟩ := ih r fun c hc => n c (List.mem_cons_of_mem _ hc)
      exact ⟨(a, b) :: ps, rfl⟩

lemma eq_map_range {β : Type*} (l : List β) (d : β) : l = (List.range l.length).map fun i => l.getD i d :=
  List.ext_getElem (by simp) fun i h _ => by simp [h]

/-- A word of blocks `cc` is a word of the list. -/
lemma sim_crosscaps {cs : List (α × Bool)} (h : IsWord (flat (cs.map cap))) :
    Sim (flat (cs.map cap)) (crosscaps cs.length) := by
  have nd : (names cs).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun a => ?_
    have e : (names (flat (cs.map cap))).count a = 2 * (names cs).count a := by
      clear h
      induction cs with
      | nil => rfl
      | cons c cs ih =>
        simp only [names, List.map_cons, flat_cons, Block.word, List.map_append, List.map_nil,
          List.count_append, List.count_cons, List.count_nil] at ih ⊢
        omega
    by_cases m : a ∈ names (flat (cs.map cap))
    · have := h.2 a m; omega
    · have := List.count_eq_zero.mpr m; omega
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ h.1
  have hcs := eq_map_range cs d
  generalize cs.length = k at *
  generalize (fun i => cs.getD i d) = ψ at *
  subst hcs
  refine ((standard ψ (crosscaps k) k ?_ ?_).trans (Sim.of_eq ?_)).symm
  · simpa [names, Function.comp_def] using nd
  · simp [crosscaps, names]
  · simp [crosscaps, flat, List.map_flatMap, List.flatMap_map, ren, Block.word]

/-- A word of blocks `aba⁻¹b⁻¹` is a word of the list. -/
lemma sim_handles {ps : List ((α × Bool) × (α × Bool))}
    (h : IsWord (flat (ps.map fun p => handle p.1 p.2))) :
    Sim (flat (ps.map fun p => handle p.1 p.2)) (handles ps.length) := by
  have nd : (names (ps.flatMap fun p => [p.1, p.2])).Nodup := by
    refine List.nodup_iff_count_le_one.mpr fun a => ?_
    have e : (names (flat (ps.map fun p => handle p.1 p.2))).count a
        = 2 * (names (ps.flatMap fun p => [p.1, p.2])).count a := by
      clear h
      induction ps with
      | nil => rfl
      | cons c cs ih =>
        simp only [List.map_cons, flat_cons, Block.word, names_append, names_nil, bar,
          List.flatMap_cons, List.count_append, List.count_cons, List.count_nil, ih]
        omega
    by_cases m : a ∈ names (flat (ps.map fun p => handle p.1 p.2))
    · have := h.2 a m; omega
    · have := List.count_eq_zero.mpr m; omega
  obtain ⟨d, -⟩ := List.exists_mem_of_ne_nil _ h.1
  have hps := eq_map_range ps (d, d)
  generalize ps.length = g at *
  generalize (fun i => ps.getD i (d, d)) = φ at *
  subst hps
  let ψ : ℕ → α × Bool := fun n => if n % 2 = 0 then (φ (n / 2)).1 else (φ (n / 2)).2
  have ψ0 (i : ℕ) : ψ (2 * i) = (φ i).1 := by simp [ψ]
  have ψ1 (i : ℕ) : ψ (2 * i + 1) = (φ i).2 := by
    have : (2 * i + 1) / 2 = i := by omega
    simp [ψ, this]
  have two (g : ℕ) : (List.range (2 * g)) = (List.range g).flatMap fun i => [2 * i, 2 * i + 1] := by
    induction g with
    | zero => rfl
    | succ g ih => rw [Nat.mul_succ, List.range_succ, List.range_succ, ih, List.range_succ]; simp
  refine ((standard ψ (handles g) (2 * g) ?_ ?_).trans (Sim.of_eq ?_)).symm
  · rw [two, List.map_flatMap]
    simpa [names, List.map_flatMap, List.flatMap_map, ψ0, ψ1] using nd
  · intro x
    simp only [handles, names, List.map_flatMap, List.mem_flatMap, List.mem_range]
    rintro ⟨i, hi, hx⟩
    simp at hx; omega
  · simp [handles, flat, List.map_flatMap, List.flatMap_map, ren, Block.word, ψ0, ψ1, bar]

/-- top.surfaces.normal-form.proof. For each word `W` the space `|W|` is homeomorphic to the sphere
`|aa⁻¹|`, to a sphere with `g ≥ 1` handles or to a sphere with `k ≥ 1` crosscaps. -/
theorem normal_form (W : Word α) (hW : IsWord W) :
    W ∼ sphere ∨ (∃ g ≥ 1, W ∼ handles g) ∨ ∃ k ≥ 1, W ∼ crosscaps k := by
  rcases Collect.collect W hW with ⟨a, h⟩ | ⟨V, hV, one, h⟩
  · refine Or.inl (h.trans (homeo ((Sim.rename (fun _ => 0) (fun _ => !a.2) _ ?_).trans (Sim.of_eq ?_))))
    · simp [names, bar]
    · simp [ren, bar, sphere]
  right
  -- all letters stand alone
  have e : V = flat (V.map raw) := by simp [flat, List.flatMap_map, Block.word]
  rw [e] at hV one h
  obtain ⟨L, g, o⟩ := Blocks.crosscaps _ _ le_rfl hV
  obtain ⟨M, g', r⟩ := Blocks.handles _ _ le_rfl g.2 o (g.1.2.mp one)
  have g := g.trans g'
  by_cases c : ∃ c, cap c ∈ M
  · obtain ⟨N, k, r, n⟩ := one_kind _ M rfl r g.2 c
    obtain ⟨cs, rfl⟩ := all_caps r n
    refine Or.inr ⟨cs.length, List.length_pos_iff.mpr ?_, h.trans (homeo ((g.trans k).1.trans (sim_crosscaps k.2)))⟩
    rintro rfl; exact k.2.1 rfl
  · push Not at c
    obtain ⟨ps, rfl⟩ := all_handles r c
    refine Or.inl ⟨ps.length, List.length_pos_iff.mpr ?_, h.trans (homeo (g.1.trans (sim_handles g.2)))⟩
    rintro rfl; exact g.2.1 rfl

end Arche.Lessons.SurfaceWords.NormalForm
