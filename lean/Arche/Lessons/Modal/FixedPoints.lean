import Arche.Lessons.Modal.Provability
import Arche.Lessons.Modal.Substitution

/-! The fixed point theorem of de Jongh and Sambin with the explicit formula. -/

namespace Arche.Lessons.Modal.FixedPoints
open Basic Fm Substitution Provability

universe u v
variable {α : Type u}

/-! ### The description `A(p) = D(□B₁(p), …, □Bₙ(p))` and the formula `F` -/

/-- `D(□B₁, …, □Bₙ)`. The variables of `D` are those of the language and `q₁, …, qₙ`. -/
def build {n : ℕ} (D : Fm (α ⊕ Fin n)) (B : Fin n → Fm α) : Fm α :=
  inst (Sum.elim var fun i => box (B i)) D

/-- Put `⊤` in place of `qᵢ` in `D`, and number the other `qⱼ` anew. -/
def drop {n : ℕ} (i : Fin (n + 1)) (D : Fm (α ⊕ Fin (n + 1))) : Fm (α ⊕ Fin n) :=
  inst (Sum.elim (fun q => var (.inl q)) (i.insertNth top fun j => var (.inr j))) D

/-- `Aᵢ(p)`, in which `⊤` stands in place of `□Bᵢ(p)`. -/
lemma build_drop {n : ℕ} (i : Fin (n + 1)) (D : Fm (α ⊕ Fin (n + 1))) (B : Fin (n + 1) → Fm α) :
    build (drop i D) (fun j => B (i.succAbove j)) =
      inst (Sum.elim var (i.insertNth top fun j => box (B (i.succAbove j)))) D := by
  rw [build, drop, inst_inst]
  refine inst_congr ?_
  rintro (q | j) -
  · rfl
  · refine Fin.succAboveCases i ?_ (fun j => ?_) j
    · simp [inst, top, neg]
    · simp [inst]

variable [DecidableEq α]

/-- The formula `F` of the atom, by recursion on `n`:
`F = D` for `n = 0`, and `F = D(□B₁(F₁), …, □Bₙ(Fₙ))` with the formula `Fᵢ` for `Aᵢ`. -/
def fix (p : α) : (n : ℕ) → Fm (α ⊕ Fin n) → (Fin n → Fm α) → Fm α
  | 0, D, B => build D B
  | n + 1, D, B =>
    build D fun i => sub p (fix p n (drop i D) fun j => B (i.succAbove j)) (B i)

omit [DecidableEq α] in
lemma occurs_drop {p : α} {n : ℕ} {i : Fin (n + 1)} {D : Fm (α ⊕ Fin (n + 1))}
    (h : ¬ Occurs (.inl p) D) : ¬ Occurs (.inl p) (drop i D) := by
  rw [drop, occurs_inst]
  rintro ⟨q | j, o, k⟩
  · simp only [Sum.elim_inl, Occurs, Sum.inl.injEq] at k
    exact h (k ▸ o)
  · revert k
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [Occurs, top, neg]

omit [DecidableEq α] in
lemma occurs_build_drop {q : α} {n : ℕ} {i : Fin (n + 1)} {D : Fm (α ⊕ Fin (n + 1))}
    {B : Fin (n + 1) → Fm α} (h : Occurs q (build (drop i D) fun j => B (i.succAbove j))) :
    Occurs q (build D B) := by
  rw [build_drop, occurs_inst] at h
  rw [build, occurs_inst]
  obtain ⟨r | j, o, k⟩ := h
  · exact ⟨_, o, k⟩
  · refine ⟨_, o, ?_⟩
    revert k
    refine Fin.succAboveCases i ?_ (fun j => ?_) j <;> simp [Occurs, top, neg]

/-- `F` contains only variables of `A(p)`, and not `p`. -/
lemma occurs_fix {p q : α} {n : ℕ} {D : Fm (α ⊕ Fin n)} {B : Fin n → Fm α}
    (h : ¬ Occurs (.inl p) D) (o : Occurs q (fix p n D B)) :
    Occurs q (build D B) ∧ q ≠ p := by
  induction n with
  | zero =>
    refine ⟨o, ?_⟩
    rintro rfl
    obtain ⟨r | j, o', k⟩ := occurs_inst.mp o
    · obtain rfl : r = q := k
      exact h o'
    · exact j.elim0
  | succ n ih =>
    obtain ⟨r | i, o', k⟩ := occurs_inst.mp o
    · obtain rfl : r = q := k
      exact ⟨occurs_inst.mpr ⟨_, o', rfl⟩, by rintro rfl; exact h o'⟩
    · obtain ⟨r, o'', k⟩ := occurs_inst.mp (show Occurs q (sub p _ (B i)) from k)
      by_cases e : r = p
      · subst e
        rw [Function.update_self] at k
        obtain ⟨a, b⟩ := ih (occurs_drop h) k
        exact ⟨occurs_build_drop a, b⟩
      · rw [Function.update_of_ne e] at k
        obtain rfl : r = q := k
        exact ⟨occurs_inst.mpr ⟨_, o', o''⟩, e⟩

omit [DecidableEq α] in
lemma guarded_build {p : α} {n : ℕ} {D : Fm (α ⊕ Fin n)} {B : Fin n → Fm α}
    (h : ¬ Occurs (.inl p) D) : Guarded p (build D B) := by
  induction D with
  | var q =>
    rcases q with q | i
    · exact fun e => h (congrArg Sum.inl e)
    · trivial
  | bot | box => trivial
  | imp X Y i j => exact ⟨i fun o => h (.inl o), j fun o => h (.inr o)⟩

omit [DecidableEq α] in
/-- Every formula in which `p` occurs only under boxes has such a description. -/
lemma exists_build {p : α} {A : Fm α} (g : Guarded p A) :
    ∃ (n : ℕ) (D : Fm (α ⊕ Fin n)) (B : Fin n → Fm α), ¬ Occurs (.inl p) D ∧ build D B = A := by
  induction A with
  | var q => exact ⟨0, var (.inl q), Fin.elim0, fun e => g (Sum.inl.inj e), rfl⟩
  | bot => exact ⟨0, bot, Fin.elim0, id, rfl⟩
  | box A => exact ⟨1, var (.inr 0), fun _ => A, fun e => Sum.inr_ne_inl e, rfl⟩
  | imp X Y i j =>
    obtain ⟨n, D, B, h, rfl⟩ := i g.1
    obtain ⟨m, E, C, k, rfl⟩ := j g.2
    refine ⟨n + m, imp (inst (Sum.elim (fun q => var (.inl q)) fun i => var (.inr (i.castAdd m))) D)
      (inst (Sum.elim (fun q => var (.inl q)) fun i => var (.inr (i.natAdd n))) E),
      Fin.append B C, ?_, ?_⟩
    · rintro (o | o) <;> obtain ⟨q | q, o, e⟩ := occurs_inst.mp o
      · exact h (by rwa [Sum.inl.inj (show Sum.inl q = Sum.inl p from e)] at o)
      · exact Sum.inr_ne_inl e
      · exact k (by rwa [Sum.inl.inj (show Sum.inl q = Sum.inl p from e)] at o)
      · exact Sum.inr_ne_inl e
    · simp only [build, inst, inst_inst]
      congr 1 <;> refine inst_congr ?_ <;> rintro (q | i) - <;> simp [inst]

/-! ### Step 1 -/

variable {W : Type v} {R : W → W → Prop} {V : α → Set W} {p : α} {A : Fm α}

/-- `U` solves `A` on `W_w`, the set of `w` and all states that `w` sees. `A(U)` is true at `v` if
`A(p)` is true at `v` for `V(p) = U`. -/
def Solves (R : W → W → Prop) (V : α → Set W) (p : α) (A : Fm α) (U : Set W) (w : W) : Prop :=
  ∀ v, v = w ∨ R w v → (v ∈ U ↔ Truth R (Function.update V p U) v A)

lemma strict_wf [Finite W] (h : Strict R) : WellFounded fun a b => R b a :=
  wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun f => h.noWalk ⟨f.1, f.2⟩⟩

/-- Step 1, there is only one solution on `W_w`. -/
lemma solves_unique [Finite W] (h : Strict R) (g : Guarded p A) {U U' : Set W} {w : W}
    (s : Solves R V p A U w) (s' : Solves R V p A U' w) :
    ∀ v, v = w ∨ R w v → (v ∈ U ↔ v ∈ U') := by
  by_contra! n
  obtain ⟨v₀, m₀, n₀⟩ := n
  -- a state of `W_w` at which they differ, such that they agree at all states that it sees
  obtain ⟨v, ⟨m, n⟩, least⟩ := (strict_wf h).has_min
    {v | (v = w ∨ R w v) ∧ ¬ (v ∈ U ↔ v ∈ U')} ⟨v₀, m₀, by tauto⟩
  refine n ?_
  rw [s v m, s' v m]
  refine truth_guarded h.trans g (fun q e _ _ _ => by simp [e]) fun x r => ?_
  simp only [Function.update_self]
  by_contra k
  refine least x ⟨.inr ?_, k⟩ r
  rcases m with rfl | m
  exacts [r, h.trans _ _ _ m r]

/-- Step 1, there is a solution on all of `W`: decide at `v` after all states that `v` sees. -/
lemma exists_solution [Finite W] (h : Strict R) (V : α → Set W) (g : Guarded p A) :
    ∃ P : Set W, ∀ w, Solves R V p A P w := by
  let P : W → Prop := (strict_wf h).fix fun v before =>
    Truth R (Function.update V p {x | ∃ r : R v x, before x r}) v A
  refine ⟨{v | P v}, fun w v _ => ?_⟩
  change P v ↔ _
  rw [show P v = _ from (strict_wf h).fix_eq _ v]
  refine truth_guarded h.trans g (fun q e _ _ _ => by simp [e]) fun x r => ?_
  simp only [Function.update_self, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, k⟩ => k, fun k => ⟨r, k⟩⟩

/-! ### Step 2 -/

omit [DecidableEq α] in
/-- If `□Bᵢ(U)` is true on `W_v`, then `A(U)` and `Aᵢ(U)` have the same truth value at `v`. -/
lemma truth_build_drop (h : Strict R) {n : ℕ} {D : Fm (α ⊕ Fin (n + 1))}
    {B : Fin (n + 1) → Fm α} {i : Fin (n + 1)} {V : α → Set W} {v : W}
    (k : ∀ x, x = v ∨ R v x → Truth R V x (box (B i))) :
    Truth R V v (build D B) ↔
      Truth R V v (build (drop i D) fun j => B (i.succAbove j)) := by
  rw [build_drop, build, truth_inst, truth_inst]
  refine truth_local h.trans ?_
  rintro (q | j) - x m
  · rfl
  · revert j
    refine Fin.succAboveCases i ?_ (fun j => ?_)
    · simpa using k x m
    · simp

/-- Step 2: `F` is true exactly at the states of `P`. -/
lemma truth_fix [Finite W] (h : Strict R) (V : α → Set W) {n : ℕ} {D : Fm (α ⊕ Fin n)}
    {B : Fin n → Fm α} (np : ¬ Occurs (.inl p) D) {P : Set W}
    (sP : ∀ w, Solves R V p (build D B) P w) (w : W) :
    Truth R V w (fix p n D B) ↔ w ∈ P := by
  induction n generalizing P w with
  | zero =>
    rw [sP w w (.inl rfl), fix, build, truth_inst, truth_inst]
    refine truth_local h.trans ?_
    rintro (q | j) o x -
    · have e : q ≠ p := by rintro rfl; exact np o
      simp [e]
    · exact j.elim0
  | succ n ih =>
    let F : Fin (n + 1) → Fm α := fun i => fix p n (drop i D) fun j => B (i.succAbove j)
    let Q : Fin (n + 1) → Set W := fun i => {v | Truth R V v (F i)}
    -- by induction `Pᵢ` solves `Aᵢ` on `W`
    have sQ : ∀ i w, Solves R V p (build (drop i D) fun j => B (i.succAbove j)) (Q i) w := by
      intro i
      obtain ⟨P', s'⟩ := exists_solution h V
        (guarded_build (B := fun j => B (i.succAbove j)) (occurs_drop (i := i) np))
      have e : Q i = P' := Set.ext fun v => ih (occurs_drop np) s' v
      rwa [e]
    -- the note: where `□Bᵢ(P)` is true on `W_v`, the sets `P` and `Pᵢ` agree
    have note : ∀ i v, (∀ x, x = v ∨ R v x → Truth R (Function.update V p P) x (box (B i))) →
        ∀ x, x = v ∨ R v x → (x ∈ P ↔ x ∈ Q i) := by
      intro i v k
      refine solves_unique h (guarded_build (occurs_drop np)) (fun x m => ?_) (sQ i v)
      rw [sP x x (.inl rfl)]
      refine truth_build_drop h fun y m' => k y ?_
      rcases m' with rfl | r
      · exact m
      · rcases m with rfl | m
        exacts [.inr r, .inr (h.trans _ _ _ m r)]
    -- so `Bᵢ(P)` and `Bᵢ(Pᵢ)` have the same truth value there
    have same : ∀ i v, (∀ x, x = v ∨ R v x → Truth R (Function.update V p P) x (box (B i))) →
        (Truth R (Function.update V p P) v (B i) ↔ Truth R (Function.update V p (Q i)) v (B i)) := by
      intro i v k
      refine truth_local h.trans fun q _ x m => ?_
      by_cases e : q = p
      · subst e; simpa using note i v k x m
      · simp [e]
    have boxes : ∀ i w, Truth R (Function.update V p P) w (box (B i)) ↔
        Truth R (Function.update V p (Q i)) w (box (B i)) := by
      intro i w
      constructor
      · intro t v r
        refine (same i v fun x m y s => t y ?_).mp (t v r)
        rcases m with rfl | m
        exacts [h.trans _ _ _ r s, h.trans _ _ _ r (h.trans _ _ _ m s)]
      · intro t
        by_contra f
        obtain ⟨v₀, r₀, f₀⟩ : ∃ v, R w v ∧ ¬ Truth R (Function.update V p P) v (B i) := by
          simpa only [truth_box, not_forall, exists_prop] using f
        -- take one that sees no other state of this kind
        obtain ⟨v, ⟨r, f⟩, least⟩ := (strict_wf h).has_min
          {v | R w v ∧ ¬ Truth R (Function.update V p P) v (B i)} ⟨v₀, r₀, f₀⟩
        have top_v : ∀ y, R v y → Truth R (Function.update V p P) y (B i) := fun y s =>
          by_contra fun g => least y ⟨h.trans _ _ _ r s, g⟩ s
        refine f ((same i v fun x m y s => top_v y ?_).mpr (t v r))
        rcases m with rfl | m
        exacts [s, h.trans _ _ _ m s]
    rw [sP w w (.inl rfl), fix, build, build, truth_inst, truth_inst]
    refine truth_local h.trans ?_
    rintro (q | i) o x -
    · have e : q ≠ p := by rintro rfl; exact np o
      simp [e]
    · refine Iff.trans ?_ (boxes i x).symm
      exact forall₂_congr fun v _ => truth_sub R V p (F i) (B i) v

/-! ### Step 3 -/

/-- `□B ∧ B` -/
def boxdot (B : Fm α) : Fm α := and B (box B)

lemma mem_GL_iff (A : Fm α) : A ∈ (GLogic : Set (Fm α)) ↔
    ∀ (W : Type u) [Nonempty W] [Finite W] (R : W → W → Prop), Strict R → Valid R A :=
  (equivalent A).out 1 2

/-- If `G ↔ A(G)` is valid, the set of the states at which `G` is true solves `A` on `W`. -/
lemma solves_of_valid {G : Fm α} (k : Valid R (iff G (sub p G A))) (V : α → Set W) (w : W) :
    Solves R V p A {v | Truth R V v G} w := by
  intro v _
  rw [← truth_sub]
  exact (truth_iff R V v _ _).mp (k V v)

/-- The formula `F` of the atom solves the equation. -/
lemma fix_solves {n : ℕ} {D : Fm (α ⊕ Fin n)} {B : Fin n → Fm α} (np : ¬ Occurs (.inl p) D) :
    iff (fix p n D B) (sub p (fix p n D B) (build D B)) ∈ (GLogic : Set (Fm α)) := by
  rw [mem_GL_iff]
  intro W _ _ R h V w
  obtain ⟨P, sP⟩ := exists_solution h V (guarded_build (B := B) np)
  have e : {v | Truth R V v (fix p n D B)} = P := Set.ext (truth_fix h V np sP)
  rw [truth_iff, truth_sub, truth_fix h V np sP, e]
  exact sP w w (.inl rfl)

/-- Two solutions are equivalent. -/
lemma solution_unique (g : Guarded p A) {F G : Fm α}
    (hF : iff F (sub p F A) ∈ (GLogic : Set (Fm α)))
    (hG : iff G (sub p G A) ∈ (GLogic : Set (Fm α))) : iff F G ∈ (GLogic : Set (Fm α)) := by
  rw [mem_GL_iff]
  intro W _ _ R h V w
  rw [truth_iff]
  exact solves_unique h g (solves_of_valid (GL_valid h hF) V w)
    (solves_of_valid (GL_valid h hG) V w) w (.inl rfl)

/-- The last formula of the theorem. -/
lemma boxdot_unique (g : Guarded p A) (q : α) :
    imp (and (boxdot (iff (var p) A)) (boxdot (iff (var q) (sub p (var q) A))))
      (iff (var p) (var q)) ∈ (GLogic : Set (Fm α)) := by
  rw [mem_GL_iff]
  intro W _ _ R h V w
  simp only [boxdot, truth_imp, truth_and, truth_box, truth_iff, truth_sub]
  rintro ⟨⟨a, a'⟩, b, b'⟩
  refine solves_unique h g (V := V) (fun v m => ?_) (fun v m => ?_) w (.inl rfl)
  · rw [Function.update_eq_self]
    rcases m with rfl | r
    exacts [a, a' v r]
  · rcases m with rfl | r
    exacts [b, b' v r]

/-- `logic.modal.fixed-points.proof` (de Jongh, Sambin). For a formula `A` in which `p` occurs only
under boxes: there is a solution `F` with the condition on its variables; two solutions are
equivalent; the formula with `p` and `q`; `A` has a description by `D` and `B₁, …, Bₙ`; and for
every such description the formula `fix p n D B`, given by the recursion of the atom, is a
solution with the condition on its variables. -/
theorem fixed_points (p : α) (A : Fm α) (g : Guarded p A) :
    (∃ F : Fm α, (∀ q, Occurs q F → Occurs q A ∧ q ≠ p) ∧
      iff F (sub p F A) ∈ (GLogic : Set (Fm α)) ∧
      ∀ G : Fm α, iff G (sub p G A) ∈ (GLogic : Set (Fm α)) → iff F G ∈ (GLogic : Set (Fm α))) ∧
    (∀ q, imp (and (boxdot (iff (var p) A)) (boxdot (iff (var q) (sub p (var q) A))))
      (iff (var p) (var q)) ∈ (GLogic : Set (Fm α))) ∧
    (∃ (n : ℕ) (D : Fm (α ⊕ Fin n)) (B : Fin n → Fm α), ¬ Occurs (.inl p) D ∧ build D B = A) ∧
    ∀ (n : ℕ) (D : Fm (α ⊕ Fin n)) (B : Fin n → Fm α), ¬ Occurs (.inl p) D → build D B = A →
      (∀ q, Occurs q (fix p n D B) → Occurs q A ∧ q ≠ p) ∧
      iff (fix p n D B) (sub p (fix p n D B) A) ∈ (GLogic : Set (Fm α)) := by
  have all : ∀ (n : ℕ) (D : Fm (α ⊕ Fin n)) (B : Fin n → Fm α), ¬ Occurs (.inl p) D →
      build D B = A → (∀ q, Occurs q (fix p n D B) → Occurs q A ∧ q ≠ p) ∧
      iff (fix p n D B) (sub p (fix p n D B) A) ∈ (GLogic : Set (Fm α)) := by
    rintro n D B np rfl
    exact ⟨fun q => occurs_fix np, fix_solves np⟩
  obtain ⟨n, D, B, np, e⟩ := exists_build g
  obtain ⟨o, s⟩ := all n D B np e
  exact ⟨⟨_, o, s, fun G => solution_unique g s⟩, boxdot_unique g, ⟨n, D, B, np, e⟩, all⟩

end Arche.Lessons.Modal.FixedPoints
