import Arche.Lessons.ModelsOfSetTheory.Shared

/-! Names, generic extensions and the forcing theorem, over a transitive set `M` in which the
axioms of ZF are true. -/

namespace Arche.Lessons.ModelsOfSetTheory.ForcingTheorem

open ZFSet FirstOrder Language Structure

universe u v

variable {M : ZFSet.{u}} {A : Set M} {α β γ : Type*}

section Definitions
variable [Fact M.IsTransitive] [M ⊨ Theory.zf]

/-- `P` is nonempty with a reflexive and transitive relation `le`, a set of pairs, both in `M`. -/
structure Ground (P le : M) : Prop where
  nonempty : ∃ p : M, p.1 ∈ P.1
  refl : ∀ p : M, p.1 ∈ P.1 → (pr p p).1 ∈ le.1
  trans : ∀ p q r : M, p.1 ∈ P.1 → q.1 ∈ P.1 → r.1 ∈ P.1 →
    (pr p q).1 ∈ le.1 → (pr q r).1 ∈ le.1 → (pr p r).1 ∈ le.1

/-- `q ≤ p` for conditions. -/
def Le (P le q p : M) : Prop := q.1 ∈ P.1 ∧ p.1 ∈ P.1 ∧ (pr q p).1 ∈ le.1

/-- A name is a set of pairs `(b, p)` in which `b` is a name and `p ∈ P`. -/
inductive IsName (P : ZFSet.{u}) : ZFSet.{u} → Prop
  | mk (a : ZFSet.{u}) (h : ∀ w ∈ a, ∃ b, ∃ p ∈ P, w = pair b p)
      (h' : ∀ b p, pair b p ∈ a → IsName P b) : IsName P a

/-- The names in `M`. -/
abbrev Nm (P : M) := {a : M // IsName P.1 a.1}

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma rank_fst_lt {b p a : ZFSet.{u}} (h : pair b p ∈ a) : rank b < rank a :=
  (rank_lt_of_mem (mem_singleton.2 rfl)).trans
    ((rank_lt_of_mem (y := ({b} : ZFSet)) (by simp [pair])).trans (rank_lt_of_mem h))

/-- The value `a_G = {b_G : (b, p) ∈ a for some p ∈ G}`. -/
noncomputable def val (G a : ZFSet.{u}) : ZFSet.{u} :=
  range fun w : (a.sep fun w ↦ ∃ b, ∃ p ∈ G, w = pair b p : ZFSet.{u}) ↦
    val G (Classical.choose (mem_sep.1 w.2).2)
termination_by rank a
decreasing_by
  obtain ⟨p, -, h⟩ := Classical.choose_spec (mem_sep.1 w.2).2
  exact rank_fst_lt (h ▸ (mem_sep.1 w.2).1)

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma mem_val {G a x : ZFSet.{u}} :
    x ∈ val G a ↔ ∃ b, ∃ p ∈ G, pair b p ∈ a ∧ val G b = x := by
  rw [val, mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨p, hp, h⟩ := Classical.choose_spec (mem_sep.1 w.2).2
    exact ⟨_, p, hp, h ▸ (mem_sep.1 w.2).1, rfl⟩
  · rintro ⟨b, p, hp, h, rfl⟩
    have hw : pair b p ∈ a.sep fun w ↦ ∃ b, ∃ p ∈ G, w = pair b p :=
      mem_sep.2 ⟨h, b, p, hp, rfl⟩
    refine ⟨⟨_, hw⟩, ?_⟩
    obtain ⟨p', -, h'⟩ := Classical.choose_spec (mem_sep.1 hw).2
    exact congrArg (val G) (pair_inj.1 h').1.symm

/-- The generic extension `M[G]`, the set of the values of all names in `M`. -/
noncomputable def Ext (P : M) (G : ZFSet.{u}) : ZFSet.{u} := range fun a : Nm P ↦ val G a.1.1

/-- The value of a name, as an element of `M[G]`. -/
noncomputable def vl {P : M} (G : ZFSet.{u}) (a : Nm P) : Ext P G :=
  ⟨val G a.1.1, mem_range.2 ⟨a, rfl⟩⟩

/-- `G ⊆ P` is a filter that meets every dense set `D ⊆ P` with `D ∈ M`. -/
structure Generic (P le : M) (G : ZFSet.{u}) : Prop where
  subset : G ⊆ P.1
  nonempty : ∃ p : M, p.1 ∈ G
  up : ∀ p q : M, p.1 ∈ G → Le P le p q → q.1 ∈ G
  directed : ∀ p q : M, p.1 ∈ G → q.1 ∈ G → ∃ r : M, r.1 ∈ G ∧ Le P le r p ∧ Le P le r q
  meets : ∀ D : M, D.1 ⊆ P.1 → (∀ p : M, p.1 ∈ P.1 → ∃ q : M, q.1 ∈ D.1 ∧ Le P le q p) →
    ∃ q : M, q.1 ∈ G ∧ q.1 ∈ D.1

/-- `p ⊩ a ∈ b`, if `R` is the relation `r ⊩ a = c`: the set of all `r` for which there is
`(c, s) ∈ b` with `r ≤ s` and `r ⊩ a = c` is dense below `p`. -/
def MemStep (P le : M) (R : M → M → M → Prop) (a b p : M) : Prop :=
  ∀ q, Le P le q p → ∃ r, Le P le r q ∧ ∃ c s : M, (pr c s).1 ∈ b.1 ∧ Le P le r s ∧ R a c r

/-- `p ⊩ a = b`, if `R` is this relation for names of smaller rank. -/
def EqStep (P le : M) (R : M → M → M → Prop) (a b p : M) : Prop :=
  ∀ c : M, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) → ∀ q, Le P le q p →
    (MemStep P le R c a q ↔ MemStep P le R c b q)

/-- The relation `p ⊩ a = b`, by recursion on the larger one of the ranks. -/
def EqF (P le a b p : M) : Prop :=
  ∀ c : M, (_ : ∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) → ∀ q, Le P le q p →
    ((∀ q', Le P le q' q → ∃ r, Le P le r q' ∧ ∃ d s : M, ∃ _ : (pr d s).1 ∈ a.1,
        Le P le r s ∧ EqF P le c d r) ↔
      ∀ q', Le P le q' q → ∃ r, Le P le r q' ∧ ∃ d s : M, ∃ _ : (pr d s).1 ∈ b.1,
        Le P le r s ∧ EqF P le c d r)
termination_by max (rank a.1) (rank b.1)
decreasing_by
  all_goals
    obtain ⟨s, h | h⟩ := ‹∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1›
  all_goals
    have h1 := (mem_of_pr h).1
    have h2 := (mem_of_pr (by assumption : (pr d _).1 ∈ _)).1
    refine max_lt ?_ ?_ <;>
      first
        | exact lt_max_of_lt_left (by assumption)
        | exact lt_max_of_lt_right (by assumption)

/-- The relation `p ⊩ a ∈ b`. -/
def MemF (P le : M) : M → M → M → Prop := MemStep P le (EqF P le)

lemma eqF_iff {P le a b p : M} : EqF P le a b p ↔ EqStep P le (EqF P le) a b p := by
  rw [EqF]; simp only [EqStep, MemStep, exists_prop]

/-- The term at a place of an atomic formula is a variable, since there are no function symbols. -/
def tv {γ : Type*} (f : β → γ) : Language.set.Term β → γ
  | .var i => f i
  | .func F _ => nomatch F

/-- The forcing relation for formulas, with names in place of the variables. Mathlib builds
formulas from `⊥`, `→` and `∀`; `φ → ψ` is read as the abbreviation of `¬(φ ∧ ¬ψ)`. -/
def Forces (P le : M) : ∀ {n}, Language.set.BoundedFormula α n → (α → M) → (Fin n → M) → M → Prop
  | _, .falsum, _, _, _ => False
  | _, .equal s t, v, xs, p => EqF P le (tv (Sum.elim v xs) s) (tv (Sum.elim v xs) t) p
  | _, .rel .mem ts, v, xs, p =>
    MemF P le (tv (Sum.elim v xs) (ts 0)) (tv (Sum.elim v xs) (ts 1)) p
  | _, .imp φ ψ, v, xs, p => ¬ ∃ q, Le P le q p ∧ Forces P le φ v xs q ∧
      ¬ ∃ r, Le P le r q ∧ Forces P le ψ v xs r
  | _, .all φ, v, xs, p => ∀ a : Nm P, Forces P le φ v (Fin.snoc xs a.1) p

end Definitions

/-! ### Step 1: definability -/

section Definability
variable [Fact M.IsTransitive] [M ⊨ Theory.zf] {P le : M}

lemma dfb_Le {f g : (α → M) → M} (hP : P ∈ A) (hl : le ∈ A) (hf : DfbF A f) (hg : DfbF A g) :
    Dfb A fun v ↦ Le P le (f v) (g v) := by
  unfold Le
  have h1 := DfbF.const (α := α) hP
  have h2 := DfbF.const (α := α) hl
  dfb [hf, hg, h1, h2]

/-- `T` is the table of the relation `p ⊩ a = b` for all `a, b` in the closed set `D`. -/
def Table (P le D T : M) : Prop :=
  (∀ a : M, a.1 ∈ D.1 → ∀ c s : M, (pr c s).1 ∈ a.1 → c.1 ∈ D.1) ∧
  ∀ a : M, a.1 ∈ D.1 → ∀ b : M, b.1 ∈ D.1 → ∀ p : M, p.1 ∈ P.1 → ((pr (pr a b) p).1 ∈ T.1 ↔
    EqStep P le (fun c d r ↦ (pr (pr c d) r).1 ∈ T.1) a b p)

/-- The formula for `p ⊩ a = b`: some table says so. -/
def EqD (P le a b p : M) : Prop :=
  ∃ D T : M, Table P le D T ∧ a.1 ∈ D.1 ∧ b.1 ∈ D.1 ∧ (pr (pr a b) p).1 ∈ T.1

lemma dfb_EqD {f g h : (α → M) → M} (hP : P ∈ A) (hl : le ∈ A) (hf : DfbF A f) (hg : DfbF A g)
    (hh : DfbF A h) : Dfb A fun v ↦ EqD P le (f v) (g v) (h v) := by
  refine Dfb.comp₃ (M := M) (p := EqD P le) ?_ hf hg hh
  unfold EqD Table EqStep MemStep
  dfb [dfb_Le hP hl ?_ ?_, DfbF.const hP]

/-- The clause for `p ⊩ a = b` refers only to pairs of smaller rank. -/
lemma eqStep_congr {R S : M → M → M → Prop} {a b p : M}
    (h : ∀ c d r : M, max (rank c.1) (rank d.1) < max (rank a.1) (rank b.1) → r.1 ∈ P.1 →
      (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) → (∃ s : M, (pr d s).1 ∈ a.1 ∨ (pr d s).1 ∈ b.1) →
      (R c d r ↔ S c d r)) :
    EqStep P le R a b p ↔ EqStep P le S a b p := by
  have hr : ∀ c, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) →
      rank c.1 < max (rank a.1) (rank b.1) := by
    rintro c ⟨s, h | h⟩
    exacts [lt_max_of_lt_left (mem_of_pr h).1, lt_max_of_lt_right (mem_of_pr h).1]
  refine forall_congr' fun c ↦ forall_congr' fun hc ↦ forall_congr' fun q ↦
    forall_congr' fun _ ↦ ?_
  have key : ∀ e : M, (∀ d s : M, (pr d s).1 ∈ e.1 → ∃ s : M, (pr d s).1 ∈ a.1 ∨ (pr d s).1 ∈ b.1) →
      (MemStep P le R c e q ↔ MemStep P le S c e q) := fun e he ↦
    forall_congr' fun q' ↦ forall_congr' fun _ ↦ exists_congr fun r ↦
      and_congr_right fun hrq ↦ exists_congr fun d ↦ exists_congr fun s ↦
        and_congr_right fun hd ↦ and_congr_right fun _ ↦
          h c d r (max_lt (hr c hc) (hr d (he d s hd))) hrq.1 hc (he d s hd)
  rw [key a fun d s h ↦ ⟨s, .inl h⟩, key b fun d s h ↦ ⟨s, .inr h⟩]

/-- Every table is correct. -/
lemma table_correct {D T : M} (h : Table P le D T) (o : Ordinal.{u}) :
    ∀ a b p : M, max (rank a.1) (rank b.1) = o → a.1 ∈ D.1 → b.1 ∈ D.1 → p.1 ∈ P.1 →
      ((pr (pr a b) p).1 ∈ T.1 ↔ EqF P le a b p) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro a b p rfl ha hb hp
    rw [h.2 a ha b hb p hp, eqF_iff]
    have hD : ∀ c, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) → c.1 ∈ D.1 := by
      rintro c ⟨s, h' | h'⟩
      exacts [h.1 a ha c s h', h.1 b hb c s h']
    exact eqStep_congr fun c d r hlt hr hc hd ↦ ih _ hlt c d r rfl (hD c hc) (hD d hd) hr

/-- The recursion can be carried out in `M`: there is a table for every stage. -/
lemma exists_table (y : M) : ∃ D T : M, Table P le D T ∧ ∀ x : M, x.1 ∈ D.1 ↔ rank x.1 < rank y.1 := by
  obtain ⟨y, hy⟩ := y
  induction y using ZFSet.inductionOn with
  | h y ih =>
    let Y : M := ⟨y, hy⟩
    obtain ⟨D, hD⟩ := stage Y
    -- below this stage the formula `EqD` is correct
    have hE : ∀ a b p : M, max (rank a.1) (rank b.1) < rank y → ∀ c d r : M,
        max (rank c.1) (rank d.1) < max (rank a.1) (rank b.1) → r.1 ∈ P.1 →
          (EqD P le c d r ↔ EqF P le c d r) := by
      intro a b p hab c d r hcd hr
      constructor
      · rintro ⟨D, T, h, hc, hd, k⟩
        exact (table_correct h _ c d r rfl hc hd hr).1 k
      · intro k
        obtain ⟨z, hz, hle⟩ := lt_rank_iff.1 hab
        obtain ⟨D, T, h, hDz⟩ := ih z hz (tr.mem_trans hz hy)
        have h1 := (hDz c).2 ((le_max_left _ _).trans_lt (hcd.trans_le hle))
        have h2 := (hDz d).2 ((le_max_right _ _).trans_lt (hcd.trans_le hle))
        exact ⟨D, T, h, h1, h2, (table_correct h _ c d r rfl h1 h2 hr).2 k⟩
    obtain ⟨T, hT⟩ := collect (p := fun x ↦ ∃ a b p : M, x = pr (pr a b) p ∧
        rank a.1 < rank Y.1 ∧ rank b.1 < rank Y.1 ∧ p.1 ∈ P.1 ∧ EqStep P le (EqD P le) a b p)
      (by
        unfold EqStep MemStep
        dfb [dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_, dfb_rank ?_ ?_,
          dfb_EqD (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_])
      (pr (pr (pr (pr Y Y) Y) P) (pr (pr Y Y) Y)) (by
        rintro x ⟨a, b, p, rfl, ha, hb, hp, -⟩
        exact pr_rank (pr_rank ha.le hb.le).le (rank_lt_of_mem hp).le)
    have hTF : ∀ a : M, a.1 ∈ D.1 → ∀ b : M, b.1 ∈ D.1 → ∀ p : M, p.1 ∈ P.1 →
        ((pr (pr a b) p).1 ∈ T.1 ↔ EqF P le a b p) := by
      intro a ha b hb p hp
      have e : EqStep P le (EqD P le) a b p ↔ EqF P le a b p := by
        rw [eqF_iff]
        exact eqStep_congr fun c d r h hr _ _ ↦
          hE a b p (max_lt ((hD a).1 ha) ((hD b).1 hb)) c d r h hr
      rw [hT, ← e]
      constructor
      · rintro ⟨a', b', p', h, -, -, -, k⟩
        obtain ⟨h1, rfl⟩ := pr_inj.1 h
        obtain ⟨rfl, rfl⟩ := pr_inj.1 h1
        exact k
      · exact fun k ↦ ⟨a, b, p, rfl, (hD a).1 ha, (hD b).1 hb, hp, k⟩
    have hcl : ∀ a : M, a.1 ∈ D.1 → ∀ c s : M, (pr c s).1 ∈ a.1 → c.1 ∈ D.1 :=
      fun a ha c s h ↦ (hD c).2 ((mem_of_pr h).1.trans ((hD a).1 ha))
    refine ⟨D, T, ⟨hcl, fun a ha b hb p hp ↦ ?_⟩, hD⟩
    rw [hTF a ha b hb p hp, eqF_iff]
    refine eqStep_congr fun c d r _ hr hc hd ↦ (hTF c ?_ d ?_ r hr).symm
    · obtain ⟨s, h | h⟩ := hc
      exacts [hcl a ha c s h, hcl b hb c s h]
    · obtain ⟨s, h | h⟩ := hd
      exacts [hcl a ha d s h, hcl b hb d s h]

lemma eqD_iff {a b p : M} (hp : p.1 ∈ P.1) : EqD P le a b p ↔ EqF P le a b p := by
  constructor
  · rintro ⟨D, T, h, ha, hb, k⟩
    exact (table_correct h _ a b p rfl ha hb hp).1 k
  · intro k
    obtain ⟨D, T, h, hD⟩ := exists_table (P := P) (le := le) (pr a b)
    have hlt := (Order.lt_succ _).trans (Order.lt_succ (Order.succ (max (rank a.1) (rank b.1))))
    rw [← rank_pr] at hlt
    have h1 := (hD a).2 ((le_max_left _ _).trans_lt hlt)
    have h2 := (hD b).2 ((le_max_right _ _).trans_lt hlt)
    exact ⟨D, T, h, h1, h2, (table_correct h _ a b p rfl h1 h2 hp).2 k⟩

/-- Step 1 for `p ⊩ a = b`. -/
lemma dfb_EqF {f g h : (α → M) → M} (hP : P ∈ A) (hl : le ∈ A) (hf : DfbF A f) (hg : DfbF A g)
    (hh : DfbF A h) : Dfb A fun v ↦ EqF P le (f v) (g v) (h v) := by
  refine Dfb.congr (p := fun v ↦ (h v).1 ∈ P.1 → EqD P le (f v) (g v) (h v)) ?_ fun v ↦ ?_
  · have h1 := DfbF.const (α := α) hP
    dfb [hh, h1, dfb_EqD hP hl hf hg hh]
  · by_cases hp : (h v).1 ∈ P.1
    · simp only [hp, true_imp_iff]; exact (eqD_iff hp).symm
    · simp only [hp, false_imp_iff, iff_true]
      rw [eqF_iff]
      exact fun c _ q hq ↦ absurd hq.2.1 hp

/-- Step 1 for `p ⊩ a ∈ b`. -/
lemma dfb_MemF {f g h : (α → M) → M} (hP : P ∈ A) (hl : le ∈ A) (hf : DfbF A f) (hg : DfbF A g)
    (hh : DfbF A h) : Dfb A fun v ↦ MemF P le (f v) (g v) (h v) := by
  refine Dfb.comp₃ (M := M) (p := MemF P le) ?_ hf hg hh
  unfold MemF MemStep
  dfb [dfb_Le hP hl ?_ ?_, dfb_EqF hP hl ?_ ?_ ?_]

/-- The formula for "`a` is a name": `a` lies in a set `N` whose elements are sets of pairs of an
element of `N` and a condition. -/
def NameD (P a : M) : Prop := ∃ N : M, a.1 ∈ N.1 ∧ ∀ x : M, x.1 ∈ N.1 → ∀ w : M, w.1 ∈ x.1 →
  ∃ b p : M, w = pr b p ∧ b.1 ∈ N.1 ∧ p.1 ∈ P.1

lemma dfb_NameD {f : (α → M) → M} (hP : P ∈ A) (hf : DfbF A f) :
    Dfb A fun v ↦ NameD P (f v) := by
  refine Dfb.comp₁ (M := M) (p := NameD P) ?_ hf
  unfold NameD
  dfb [DfbF.const hP]

lemma isName_of_nameD {a : M} (h : NameD P a) : IsName P.1 a.1 := by
  obtain ⟨N, ha, hN⟩ := h
  obtain ⟨a, haM⟩ := a
  have key : ∀ o : Ordinal.{u}, ∀ a : M, rank a.1 = o → a.1 ∈ N.1 → IsName P.1 a.1 := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      rintro a rfl ha
      refine .mk _ (fun w hw ↦ ?_) fun b p hbp ↦ ?_
      · obtain ⟨b, p, h, -, hp⟩ := hN a ha (el hw) hw
        exact ⟨b.1, p.1, hp, congrArg Subtype.val h⟩
      · obtain ⟨b', p', h, hb, -⟩ := hN a ha (el hbp) hbp
        have e := (pair_inj.1 (congrArg Subtype.val h : pair b p = pair b'.1 p'.1)).1
        subst e
        exact ih _ (rank_fst_lt hbp) b' rfl hb
  exact key _ ⟨a, haM⟩ rfl ha

lemma nameD_iff {a : M} : NameD P a ↔ IsName P.1 a.1 := by
  refine ⟨isName_of_nameD, fun ha ↦ ?_⟩
  -- by induction the names of rank below `y` form a set in `M`
  have key : ∀ (o : Ordinal.{u}) (a : M), rank a.1 = o → IsName P.1 a.1 → NameD P a := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      rintro a rfl ha
      obtain ⟨N, hN⟩ := collect (p := fun x ↦ (rank x.1 < rank a.1 ∧ NameD P x) ∨ x = a)
        (by dfb [dfb_rank ?_ ?_, dfb_NameD (Set.mem_univ _) ?_, DfbF.const (Set.mem_univ a)])
        (pr a a) (by
          have h : rank a.1 < rank (pr a a).1 := by
            rw [rank_pr, max_self]
            exact (Order.lt_succ _).trans (Order.lt_succ _)
          rintro x (h' | rfl)
          exacts [h'.1.trans h, h])
      refine ⟨N, (hN a).2 (.inr rfl), fun x hx w hw ↦ ?_⟩
      have hx' : IsName P.1 x.1 ∧ rank x.1 ≤ rank a.1 := by
        rcases (hN x).1 hx with h | rfl
        exacts [⟨isName_of_nameD h.2, h.1.le⟩, ⟨ha, le_rfl⟩]
      obtain ⟨⟨_, h1, h2⟩, hle⟩ := hx'
      obtain ⟨w, hwM⟩ := w
      obtain ⟨b, p, hp, rfl⟩ := h1 w hw
      obtain ⟨hb, hpM⟩ := comp_mem hw
      have hlt := (rank_fst_lt hw).trans_le hle
      exact ⟨⟨b, hb⟩, ⟨p, hpM⟩, Subtype.ext rfl, (hN ⟨b, hb⟩).2
        (.inl ⟨hlt, ih _ hlt ⟨b, hb⟩ rfl (h2 b p hw)⟩), hp⟩
  exact key _ a rfl ha

lemma dfb_IsName {f : (α → M) → M} (hP : P ∈ A) (hf : DfbF A f) :
    Dfb A fun v ↦ IsName P.1 (f v).1 := (dfb_NameD hP hf).congr fun _ ↦ nameD_iff.symm

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] in
lemma weaken {f : (γ → M) → M} (hf : DfbF A f) :
    DfbF A fun w : γ ⊕ Unit → M ↦ f fun i ↦ w (Sum.inl i) := by
  refine ModelsOfSetTheory.DfbF.of_graph ?_
  exact Dfb.congr (Set.Definable.preimage_comp
    (fun i : Option γ ↦ i.map Sum.inl) hf) fun w ↦ Iff.rfl

/-- Step 1 for all formulas, by induction on the structure. -/
lemma dfb_Forces (hP : P ∈ A) (hl : le ∈ A) {α : Type*} {n : ℕ}
    (φ : Language.set.BoundedFormula α n) :
    ∀ {γ : Type v} (V : α → (γ → M) → M) (X : Fin n → (γ → M) → M) (p : (γ → M) → M),
      (∀ i, DfbF A (V i)) → (∀ i, DfbF A (X i)) → DfbF A p →
      Dfb A fun w ↦ Forces P le φ (fun i ↦ V i w) (fun i ↦ X i w) (p w) := by
  have ht : ∀ {n : ℕ} {γ : Type v} (V : α → (γ → M) → M) (X : Fin n → (γ → M) → M),
      (∀ i, DfbF A (V i)) → (∀ i, DfbF A (X i)) → ∀ t : Language.set.Term (α ⊕ Fin n),
      DfbF A fun w ↦ tv (Sum.elim (fun i ↦ V i w) (fun i ↦ X i w)) t := by
    intro n γ V X hV hX t
    rcases t with (i | i) | F
    · exact hV i
    · exact hX i
    · exact nomatch F
  induction φ with
  | falsum => intro γ V X p _ _ _; exact Dfb.const False
  | equal s t =>
    intro γ V X p hV hX hp
    exact dfb_EqF hP hl (ht V X hV hX s) (ht V X hV hX t) hp
  | rel R ts =>
    intro γ V X p hV hX hp
    cases R
    exact dfb_MemF hP hl (ht V X hV hX _) (ht V X hV hX _) hp
  | imp φ ψ h₁ h₂ =>
    intro γ V X p hV hX hp
    simp only [Forces]
    refine .not (.ex (.and (dfb_Le hP hl (.proj _) (weaken hp)) (.and ?_ (.not (.ex
      (.and (dfb_Le hP hl (.proj _) (.proj _)) ?_))))))
    · exact h₁ _ _ _ (fun i ↦ (weaken (hV i))) (fun i ↦ (weaken (hX i))) (.proj _)
    · exact h₂ _ _ _ (fun i ↦ (weaken (weaken (hV i)))) (fun i ↦ (weaken (weaken (hX i)))) (.proj _)
  | @all n φ ih =>
    intro γ V X p hV hX hp
    refine Dfb.congr (p := fun w ↦ ∀ a : M, IsName P.1 a.1 →
      Forces P le φ (fun i ↦ V i w) (Fin.snoc (fun i ↦ X i w) a) (p w)) ?_ fun w ↦ ?_
    · refine .all (.imp (dfb_IsName hP (.proj _)) ?_)
      refine Dfb.congr (ih (γ := γ ⊕ Unit) (fun i w ↦ V i fun j ↦ w (Sum.inl j))
        (Fin.snoc (α := fun _ ↦ (γ ⊕ Unit → M) → M) (fun i w ↦ X i fun j ↦ w (Sum.inl j))
          fun w ↦ w (Sum.inr ())) (fun w ↦ p fun j ↦ w (Sum.inl j))
        (fun i ↦ (weaken (hV i))) (fun i ↦ ?_) (weaken hp)) fun w ↦ ?_
      · refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · simpa only [Fin.snoc_last] using ModelsOfSetTheory.DfbF.proj _
        · simpa only [Fin.snoc_castSucc] using (weaken (hX i))
      · refine iff_of_eq (congrArg (fun xs ↦ Forces P le φ _ xs _) (funext fun i ↦ ?_))
        refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    · simp only [Forces, Subtype.forall]

end Definability

/-! ### Step 2: part (b) -/

section Order
variable [Fact M.IsTransitive] [M ⊨ Theory.zf] {P le : M} (hg : Ground P le)
include hg

lemma Ground.le_refl {p : M} (hp : p.1 ∈ P.1) : Le P le p p := ⟨hp, hp, hg.refl p hp⟩

lemma Ground.le_trans {p q r : M} (h : Le P le p q) (h' : Le P le q r) : Le P le p r :=
  ⟨h.1, h'.2.1, hg.trans p q r h.1 h.2.1 h'.2.1 h.2.2 h'.2.2⟩

lemma mem_mono {a b p q : M} (h : MemF P le a b p) (hq : Le P le q p) : MemF P le a b q :=
  fun r hr ↦ h r (hg.le_trans hr hq)

lemma eq_mono {a b p q : M} (h : EqF P le a b p) (hq : Le P le q p) : EqF P le a b q := by
  rw [eqF_iff] at h ⊢
  exact fun c hc r hr ↦ h c hc r (hg.le_trans hr hq)

/-- The set of the conditions with the property `F` is dense below `p`. -/
def DenseBelow (P le : M) (F : M → Prop) (p : M) : Prop :=
  ∀ q, Le P le q p → ∃ r, Le P le r q ∧ F r

lemma mem_dense {a b p : M} (h : DenseBelow P le (MemF P le a b) p) : MemF P le a b p := by
  intro q hq
  obtain ⟨r, hr, h'⟩ := h q hq
  obtain ⟨r', hr', h''⟩ := h' r (hg.le_refl hr.1)
  exact ⟨r', hg.le_trans hr' hr, h''⟩

lemma eq_dense {a b p : M} (h : DenseBelow P le (EqF P le a b) p) : EqF P le a b p := by
  rw [eqF_iff]
  intro c hc q hq
  constructor
  · intro hca
    refine mem_dense hg fun q' hq' ↦ ?_
    obtain ⟨r, hr, h'⟩ := h q' (hg.le_trans hq' hq)
    exact ⟨r, hr, (eqF_iff.1 h' c hc r (hg.le_refl hr.1)).1
      (mem_mono hg hca (hg.le_trans hr hq'))⟩
  · intro hcb
    refine mem_dense hg fun q' hq' ↦ ?_
    obtain ⟨r, hr, h'⟩ := h q' (hg.le_trans hq' hq)
    exact ⟨r, hr, (eqF_iff.1 h' c hc r (hg.le_refl hr.1)).2
      (mem_mono hg hcb (hg.le_trans hr hq'))⟩

/-- Part (b), the first claim. -/
lemma mono {n : ℕ} (φ : Language.set.BoundedFormula α n) : ∀ (v : α → M) (xs : Fin n → M) {p q : M},
    Forces P le φ v xs p → Le P le q p → Forces P le φ v xs q := by
  induction φ with
  | falsum => intro v xs p q h _; exact h
  | equal s t => intro v xs p q h hq; exact eq_mono hg h hq
  | rel R ts => intro v xs p q h hq; cases R; exact mem_mono hg h hq
  | imp φ ψ _ _ =>
    rintro v xs p q h hq ⟨r, hr, h'⟩
    exact h ⟨r, hg.le_trans hr hq, h'⟩
  | all φ ih => intro v xs p q h hq a; exact ih _ _ (h a) hq

/-- Part (b), the second claim. -/
lemma dense {n : ℕ} (φ : Language.set.BoundedFormula α n) : ∀ (v : α → M) (xs : Fin n → M) {p : M},
    p.1 ∈ P.1 → DenseBelow P le (Forces P le φ v xs) p → Forces P le φ v xs p := by
  induction φ with
  | falsum => intro v xs p hp h; exact (h p (hg.le_refl hp)).choose_spec.2
  | equal s t => intro v xs p _ h; exact eq_dense hg h
  | rel R ts => intro v xs p _ h; cases R; exact mem_dense hg h
  | imp φ ψ _ _ =>
    rintro v xs p _ h ⟨q, hq, h1, h2⟩
    obtain ⟨r, hr, h'⟩ := h q hq
    exact h' ⟨r, hg.le_refl hr.1, mono hg φ v xs h1 hr,
      fun ⟨r', hr', h3⟩ ↦ h2 ⟨r', hg.le_trans hr' hr, h3⟩⟩
  | all φ ih =>
    intro v xs p hp h a
    refine ih _ _ hp fun q hq ↦ ?_
    obtain ⟨r, hr, h'⟩ := h q hq
    exact ⟨r, hr, h' a⟩

omit hg in
lemma forces_not {n : ℕ} (φ : Language.set.BoundedFormula α n) (v : α → M) (xs : Fin n → M) (p : M) :
    Forces P le ∼φ v xs p ↔ ¬ ∃ q, Le P le q p ∧ Forces P le φ v xs q := by
  show (¬ ∃ q, Le P le q p ∧ Forces P le φ v xs q ∧ ¬ ∃ r, Le P le r q ∧ False) ↔ _
  simp

lemma forces_and {n : ℕ} (φ ψ : Language.set.BoundedFormula α n) (v : α → M) (xs : Fin n → M)
    {p : M} (hp : p.1 ∈ P.1) :
    Forces P le (φ ⊓ ψ) v xs p ↔ Forces P le φ v xs p ∧ Forces P le ψ v xs p := by
  have h0 : Forces P le (φ ⊓ ψ) v xs p ↔ ¬ ∃ q, Le P le q p ∧ ¬ ∃ r, Le P le r q ∧
      Forces P le φ v xs r ∧ ¬ ∃ s, Le P le s r ∧ Forces P le (∼ψ) v xs s := forces_not _ v xs p
  rw [h0]
  constructor
  · intro h
    have key : ∀ q, Le P le q p → ∃ r, Le P le r q ∧ Forces P le φ v xs r ∧
        Forces P le ψ v xs r := by
      intro q hq
      by_contra hne
      refine h ⟨q, hq, ?_⟩
      rintro ⟨r, hr, h1, h2⟩
      refine h2 ⟨r, hg.le_refl hr.1, (forces_not ψ v xs r).2 ?_⟩
      rintro ⟨s, hs, h3⟩
      exact hne ⟨s, hg.le_trans hs hr, mono hg φ v xs h1 hs, h3⟩
    exact ⟨dense hg φ v xs hp fun q hq ↦ (key q hq).imp fun r hr ↦ ⟨hr.1, hr.2.1⟩,
      dense hg ψ v xs hp fun q hq ↦ (key q hq).imp fun r hr ↦ ⟨hr.1, hr.2.2⟩⟩
  · rintro ⟨h1, h2⟩ ⟨q, hq, h⟩
    refine h ⟨q, hg.le_refl hq.1, mono hg φ v xs h1 hq, ?_⟩
    rintro ⟨s, hs, h3⟩
    exact (forces_not ψ v xs s).1 h3 ⟨s, hg.le_refl hs.1,
      mono hg ψ v xs h2 (hg.le_trans hs hq)⟩

/-! ### Steps 3 to 7: truth -/

variable {G : ZFSet.{u}} (hG : Generic P le G)
include hG

/-- A generic filter meets a definable set that is dense below one of its elements; see the
definition of generic filters. -/
lemma Generic.meets_below {F : M → Prop} (hF : Dfb Set.univ fun v : Fin 1 → M ↦ F (v 0)) {p : M}
    (hp : p.1 ∈ G) (h : DenseBelow P le F p) : ∃ q : M, q.1 ∈ G ∧ F q := by
  obtain ⟨D, hD⟩ := separate (p := fun q ↦ F q ∨ ¬ ∃ r, Le P le r q ∧ Le P le r p)
    (by dfb [hF.comp₁ ?_, dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_,
          DfbF.const (Set.mem_univ p)]) P
  obtain ⟨q, hq, hqD⟩ := hG.meets D (fun x hx ↦ ((hD (el hx)).1 hx).1) fun q hq ↦ by
    by_cases hc : ∃ r, Le P le r q ∧ Le P le r p
    · obtain ⟨r, h1, h2⟩ := hc
      obtain ⟨r', h3, h4⟩ := h r h2
      exact ⟨r', (hD r').2 ⟨h3.1, .inl h4⟩, hg.le_trans h3 h1⟩
    · exact ⟨q, (hD q).2 ⟨hq, .inr hc⟩, hg.le_refl hq⟩
  rcases ((hD q).1 hqD).2 with h' | h'
  · exact ⟨q, hq, h'⟩
  · obtain ⟨r, -, h1, h2⟩ := hG.directed q p hq hp
    exact absurd ⟨r, h1, h2⟩ h'

/-- A definable property is decided by an element of `G`. -/
lemma Generic.decide {F : M → Prop} (hF : Dfb Set.univ fun v : Fin 1 → M ↦ F (v 0)) :
    ∃ p : M, p.1 ∈ G ∧ (F p ∨ ¬ ∃ q, Le P le q p ∧ F q) := by
  obtain ⟨p, hp⟩ := hG.nonempty
  refine hG.meets_below hg (F := fun p ↦ F p ∨ ¬ ∃ q, Le P le q p ∧ F q)
    (by dfb [hF.comp₁ ?_, dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_]) hp fun q hq ↦ ?_
  by_cases h : ∃ r, Le P le r q ∧ F r
  · obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, .inl h⟩
  · exact ⟨q, hg.le_refl hq.1, .inr h⟩

omit hg hG in
lemma eq_self (a p : M) : EqF P le a a p := eqF_iff.2 fun _ _ _ _ ↦ Iff.rfl

/-- Steps 4 and 6: the claim for `a ∈ b` follows from the claims for `a = c`, `c ∈ dom b`. -/
lemma truth_mem {a b : M} (h : ∀ c s : M, (pr c s).1 ∈ b.1 →
    ((∃ p : M, p.1 ∈ G ∧ EqF P le a c p) ↔ val G a.1 = val G c.1)) :
    (∃ p : M, p.1 ∈ G ∧ MemF P le a b p) ↔ val G a.1 ∈ val G b.1 := by
  constructor
  · -- step 4
    rintro ⟨p, hp, hab⟩
    obtain ⟨q, hq, c, s, hcs, hqs, he⟩ := hG.meets_below hg
      (F := fun r ↦ ∃ c s : M, (pr c s).1 ∈ b.1 ∧ Le P le r s ∧ EqF P le a c r)
      (by dfb [dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_, DfbF.const (Set.mem_univ b),
            DfbF.const (Set.mem_univ a), dfb_EqF (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_])
      hp hab
    exact mem_val.2 ⟨c.1, s.1, hG.up q s hq hqs, hcs, ((h c s hcs).1 ⟨q, hq, he⟩).symm⟩
  · -- step 6
    intro hab
    obtain ⟨c, s, hs, hcs, e⟩ := mem_val.1 hab
    obtain ⟨hcM, hsM⟩ := comp_mem hcs
    obtain ⟨p', hp', he⟩ := (h ⟨c, hcM⟩ ⟨s, hsM⟩ hcs).2 e.symm
    obtain ⟨p, hp, h1, h2⟩ := hG.directed p' ⟨s, hsM⟩ hp' hs
    exact ⟨p, hp, fun q hq ↦ ⟨q, hg.le_refl hq.1, ⟨c, hcM⟩, ⟨s, hsM⟩, hcs, hg.le_trans hq h2,
      eq_mono hg he (hg.le_trans hq h1)⟩⟩

/-- Steps 3 and 5, with the claims for `a ∈ b` of the steps 4 and 6: the claim for `a = b`, by
induction on the larger one of the ranks. -/
lemma truth_eq (o : Ordinal.{u}) : ∀ a b : M, max (rank a.1) (rank b.1) = o →
    IsName P.1 a.1 → IsName P.1 b.1 →
    ((∃ p : M, p.1 ∈ G ∧ EqF P le a b p) ↔ val G a.1 = val G b.1) := by
  induction o using WellFoundedLT.induction with
  | ind o ih =>
    rintro a b rfl ⟨_, -, ha⟩ ⟨_, -, hb⟩
    have hr : ∀ c, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) →
        rank c.1 < max (rank a.1) (rank b.1) ∧ IsName P.1 c.1 := by
      rintro c ⟨s, h | h⟩
      exacts [⟨lt_max_of_lt_left (mem_of_pr h).1, ha _ _ h⟩,
        ⟨lt_max_of_lt_right (mem_of_pr h).1, hb _ _ h⟩]
    -- the claims for `c ∈ a` and `c ∈ b`
    have hca : ∀ c, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) →
        ((∃ p : M, p.1 ∈ G ∧ MemF P le c a p) ↔ val G c.1 ∈ val G a.1) := fun c hc ↦
      truth_mem hg hG fun d s hd ↦ ih _ (max_lt (hr c hc).1 (hr d ⟨s, .inl hd⟩).1) c d rfl
        (hr c hc).2 (hr d ⟨s, .inl hd⟩).2
    have hcb : ∀ c, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) →
        ((∃ p : M, p.1 ∈ G ∧ MemF P le c b p) ↔ val G c.1 ∈ val G b.1) := fun c hc ↦
      truth_mem hg hG fun d s hd ↦ ih _ (max_lt (hr c hc).1 (hr d ⟨s, .inr hd⟩).1) c d rfl
        (hr c hc).2 (hr d ⟨s, .inr hd⟩).2
    constructor
    · -- step 3
      rintro ⟨p, hp, he⟩
      rw [eqF_iff] at he
      have self : ∀ e c s q : M, (pr c s).1 ∈ e.1 → Le P le q s → MemF P le c e q :=
        fun e c s q h hq r hr ↦ ⟨r, hg.le_refl hr.1, c, s, h, hg.le_trans hr hq, eq_self c r⟩
      ext w
      constructor
      · intro hw
        obtain ⟨c, s, hs, hcs, rfl⟩ := mem_val.1 hw
        obtain ⟨hcM, hsM⟩ := comp_mem hcs
        obtain ⟨q, hq, h1, h2⟩ := hG.directed p ⟨s, hsM⟩ hp hs
        have hc : ∃ t : M, (pr ⟨c, hcM⟩ t).1 ∈ a.1 ∨ (pr ⟨c, hcM⟩ t).1 ∈ b.1 :=
          ⟨⟨s, hsM⟩, .inl hcs⟩
        exact (hcb ⟨c, hcM⟩ hc).1 ⟨q, hq, (he _ hc q h1).1 (self a _ ⟨s, hsM⟩ q hcs h2)⟩
      · intro hw
        obtain ⟨c, s, hs, hcs, rfl⟩ := mem_val.1 hw
        obtain ⟨hcM, hsM⟩ := comp_mem hcs
        obtain ⟨q, hq, h1, h2⟩ := hG.directed p ⟨s, hsM⟩ hp hs
        have hc : ∃ t : M, (pr ⟨c, hcM⟩ t).1 ∈ a.1 ∨ (pr ⟨c, hcM⟩ t).1 ∈ b.1 :=
          ⟨⟨s, hsM⟩, .inr hcs⟩
        exact (hca ⟨c, hcM⟩ hc).1 ⟨q, hq, (he _ hc q h1).2 (self b _ ⟨s, hsM⟩ q hcs h2)⟩
    · -- step 5
      intro hv
      obtain ⟨p₀, hp₀⟩ := hG.nonempty
      let D : M → Prop := fun p ↦ EqF P le a b p ∨
        ∃ c : M, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) ∧
          ((MemF P le c a p ∧ ¬ ∃ q, Le P le q p ∧ MemF P le c b q) ∨
           (MemF P le c b p ∧ ¬ ∃ q, Le P le q p ∧ MemF P le c a q))
      have hD : DenseBelow P le D p₀ := by
        intro p hp
        by_cases h : EqF P le a b p
        · exact ⟨p, hg.le_refl hp.1, .inl h⟩
        -- a condition that forces `c ∈ e` but not `c ∈ e'`
        have key : ∀ c e e' q : M, MemF P le c e q → ¬ MemF P le c e' q →
            ∃ r, Le P le r q ∧ MemF P le c e r ∧ ¬ ∃ s, Le P le s r ∧ MemF P le c e' s := by
          intro c e e' q h1 h2
          by_contra hne
          refine h2 (mem_dense hg fun r hr ↦ ?_)
          by_contra hr'
          exact hne ⟨r, hr, mem_mono hg h1 hr, hr'⟩
        rw [eqF_iff] at h
        simp only [EqStep, not_forall] at h
        obtain ⟨c, hc, q, hq, hne⟩ := h
        by_cases h1 : MemF P le c a q
        · obtain ⟨r, hr, h3⟩ := key c a b q h1 fun h2 ↦ hne ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          exact ⟨r, hg.le_trans hr hq, .inr ⟨c, hc, .inl h3⟩⟩
        · have h2 : MemF P le c b q := by
            by_contra h2
            exact hne ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
          obtain ⟨r, hr, h3⟩ := key c b a q h2 h1
          exact ⟨r, hg.le_trans hr hq, .inr ⟨c, hc, .inr h3⟩⟩
      obtain ⟨p, hp, h⟩ := hG.meets_below hg (F := D) (by
        dfb [dfb_Le (Set.mem_univ _) (Set.mem_univ _) ?_ ?_, DfbF.const (Set.mem_univ b),
            DfbF.const (Set.mem_univ a), dfb_EqF (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_,
            dfb_MemF (Set.mem_univ _) (Set.mem_univ _) ?_ ?_ ?_]) hp₀ hD
      rcases h with h | ⟨c, hc, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨p, hp, h⟩
      · obtain ⟨p', hp', h3⟩ := (hcb c hc).2 (hv ▸ (hca c hc).1 ⟨p, hp, h1⟩)
        obtain ⟨r, -, h4, h5⟩ := hG.directed p p' hp hp'
        exact absurd ⟨r, h4, mem_mono hg h3 h5⟩ h2
      · obtain ⟨p', hp', h3⟩ := (hca c hc).2 (hv ▸ (hcb c hc).1 ⟨p, hp, h1⟩)
        obtain ⟨r, -, h4, h5⟩ := hG.directed p p' hp hp'
        exact absurd ⟨r, h4, mem_mono hg h3 h5⟩ h2

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] hg hG in
lemma realize_tv {δ β : Type*} [Language.set.Structure δ] (f : β → δ) (t : Language.set.Term β) :
    t.realize f = tv f t := by
  cases t with
  | var i => rfl
  | func F _ => exact nomatch F

omit [Fact M.IsTransitive] [M ⊨ Theory.zf] hg hG in
lemma tv_comp {δ ε β : Type*} (g : δ → ε) (f : β → δ) (t : Language.set.Term β) :
    tv (fun i ↦ g (f i)) t = g (tv f t) := by
  cases t with
  | var i => rfl
  | func F _ => exact nomatch F

/-- Step 7. Truth for all formulas, by induction on the structure. -/
lemma truth {n : ℕ} (φ : Language.set.BoundedFormula α n) :
    ∀ (v : α → Nm P) (xs : Fin n → Nm P),
      φ.Realize (fun i ↦ vl G (v i)) (fun i ↦ vl G (xs i)) ↔
        ∃ p : M, p.1 ∈ G ∧ Forces P le φ (fun i ↦ (v i).1) (fun i ↦ (xs i).1) p := by
  have hterm : ∀ {n : ℕ} (v : α → Nm P) (xs : Fin n → Nm P) (t : Language.set.Term (α ⊕ Fin n)),
      ∃ a : Nm P, t.realize (Sum.elim (fun i ↦ vl G (v i)) (fun i ↦ vl G (xs i))) = vl G a ∧
        tv (Sum.elim (fun i ↦ (v i).1) (fun i ↦ (xs i).1)) t = a.1 := by
    intro n v xs t
    rcases t with (i | i) | F
    exacts [⟨v i, rfl, rfl⟩, ⟨xs i, rfl, rfl⟩, nomatch F]
  have hall : ∀ a b : Nm P,
      ((∃ p : M, p.1 ∈ G ∧ EqF P le a.1 b.1 p) ↔ val G a.1.1 = val G b.1.1) :=
    fun a b ↦ truth_eq hg hG _ a.1 b.1 rfl a.2 b.2
  -- the set of the conditions with a property that is given by forcing is definable
  have hdef : ∀ {n : ℕ} (φ : Language.set.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      Dfb Set.univ fun w : Fin 1 → M ↦ Forces P le φ v xs (w 0) := fun φ v xs ↦
    dfb_Forces (Set.mem_univ _) (Set.mem_univ _) φ (fun i _ ↦ v i) (fun i _ ↦ xs i) (fun w ↦ w 0)
      (fun i ↦ .const (Set.mem_univ _)) (fun i ↦ .const (Set.mem_univ _)) (.proj 0)
  induction φ with
  | falsum => intro v xs; simp [Forces, BoundedFormula.Realize]
  | equal s t =>
    intro v xs
    obtain ⟨a, h1, h2⟩ := hterm v xs s
    obtain ⟨b, h3, h4⟩ := hterm v xs t
    simp only [Forces, BoundedFormula.Realize, h1, h2, h3, h4]
    rw [hall a b, Subtype.ext_iff]; rfl
  | rel R ts =>
    intro v xs
    cases R
    obtain ⟨a, h1, h2⟩ := hterm v xs (ts 0)
    obtain ⟨b, h3, h4⟩ := hterm v xs (ts 1)
    simp only [Forces, BoundedFormula.Realize, h2, h4]
    rw [truth_mem hg hG fun c s hc ↦ ?_]
    · show ((ts 0).realize (Sum.elim (fun i ↦ vl G (v i)) fun i ↦ vl G (xs i)) : Ext P G).1 ∈
        ((ts 1).realize (Sum.elim (fun i ↦ vl G (v i)) fun i ↦ vl G (xs i)) : Ext P G).1 ↔ _
      rw [h1, h3]; rfl
    · obtain ⟨_, -, hb⟩ := b.2
      exact hall a ⟨c, hb _ _ hc⟩
  | imp φ ψ h₁ h₂ =>
    intro v xs
    simp only [BoundedFormula.Realize]
    rw [h₁ v xs, h₂ v xs]
    have hφ := hdef φ (fun i ↦ (v i).1) (fun i ↦ (xs i).1)
    have hψ := hdef ψ (fun i ↦ (v i).1) (fun i ↦ (xs i).1)
    constructor
    · intro h
      -- the set of all `p` that force `φ → ψ`, or force `φ` and `¬ψ`, is dense
      obtain ⟨p₀, hp₀⟩ := hG.nonempty
      obtain ⟨p, hp, h' | ⟨h1, h2⟩⟩ := hG.meets_below hg (p := p₀)
        (F := fun p ↦ Forces P le (φ.imp ψ) (fun i ↦ (v i).1) (fun i ↦ (xs i).1) p ∨
          (Forces P le φ (fun i ↦ (v i).1) (fun i ↦ (xs i).1) p ∧
            ¬ ∃ r, Le P le r p ∧ Forces P le ψ (fun i ↦ (v i).1) (fun i ↦ (xs i).1) r))
        (by
          have := hdef (φ.imp ψ) (fun i ↦ (v i).1) (fun i ↦ (xs i).1)
          exact .or this (.and hφ (.not (.ex (.and (dfb_Le (Set.mem_univ _) (Set.mem_univ _)
            (.proj _) (.proj _)) (hψ.comp₁ (.proj _))))))) hp₀ (by
          intro q hq
          by_cases h : Forces P le (φ.imp ψ) (fun i ↦ (v i).1) (fun i ↦ (xs i).1) q
          · exact ⟨q, hg.le_refl hq.1, .inl h⟩
          · obtain ⟨r, hr, h'⟩ := not_not.1 h
            exact ⟨r, hr, .inr h'⟩)
      · exact ⟨p, hp, h'⟩
      · obtain ⟨p', hp', h3⟩ := h ⟨p, hp, h1⟩
        obtain ⟨r, -, h4, h5⟩ := hG.directed p p' hp hp'
        exact absurd ⟨r, h4, mono hg ψ _ _ h3 h5⟩ h2
    · rintro ⟨p, hp, h⟩ ⟨p₁, hp₁, h1⟩
      obtain ⟨p₂, hp₂, h2 | h2⟩ := hG.decide hg hψ
      · exact ⟨p₂, hp₂, h2⟩
      · obtain ⟨r, hr, h3, h4⟩ := hG.directed p p₁ hp hp₁
        obtain ⟨s, -, h5, h6⟩ := hG.directed r p₂ hr hp₂
        exact absurd ⟨s, hg.le_trans h5 h3, mono hg φ _ _ h1 (hg.le_trans h5 h4),
          fun ⟨t, ht, h7⟩ ↦ h2 ⟨t, hg.le_trans ht h6, h7⟩⟩ h
  | @all n φ ih =>
    intro v xs
    have hs : ∀ a : Nm P, φ.Realize (fun i ↦ vl G (v i))
        (Fin.snoc (fun i ↦ vl G (xs i)) (vl G a)) ↔ ∃ p : M, p.1 ∈ G ∧
          Forces P le φ (fun i ↦ (v i).1) (Fin.snoc (fun i ↦ (xs i).1) a.1) p := by
      intro a
      have := ih v (Fin.snoc xs a)
      convert this using 2
      · ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
      · ext p
        refine and_congr_right fun _ ↦ iff_of_eq (congrArg (fun xs ↦ Forces P le φ _ xs p) ?_)
        ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
    simp only [BoundedFormula.Realize]
    constructor
    · intro h
      obtain ⟨p₀, hp₀⟩ := hG.nonempty
      -- the set of all `p` that force `∀ x φ(x)` or force `¬φ(a)` for some name `a`
      obtain ⟨p, hp, h' | ⟨a, ha, h'⟩⟩ := hG.meets_below hg (p := p₀)
        (F := fun p ↦ Forces P le φ.all (fun i ↦ (v i).1) (fun i ↦ (xs i).1) p ∨
          ∃ a : M, IsName P.1 a.1 ∧ ¬ ∃ r, Le P le r p ∧
            Forces P le φ (fun i ↦ (v i).1) (Fin.snoc (fun i ↦ (xs i).1) a) r)
        (by
          have h1 : Dfb Set.univ fun w : (Fin 1 ⊕ Unit) ⊕ Unit → M ↦ Forces P le φ
              (fun i ↦ (v i).1) (Fin.snoc (fun i ↦ (xs i).1) (w (Sum.inl (Sum.inr ()))))
              (w (Sum.inr ())) := by
            refine Dfb.congr (dfb_Forces (P := P) (le := le) (Set.mem_univ _) (Set.mem_univ _) φ
              (γ := (Fin 1 ⊕ Unit) ⊕ Unit) (fun i _ ↦ (v i).1)
              (Fin.snoc (α := fun _ ↦ ((Fin 1 ⊕ Unit) ⊕ Unit → M) → M) (fun i _ ↦ (xs i).1)
                fun w ↦ w (Sum.inl (Sum.inr ()))) (fun w ↦ w (Sum.inr ()))
              (fun i ↦ .const (Set.mem_univ _)) (fun i ↦ ?_) (.proj _)) fun w ↦ ?_
            · refine Fin.lastCases ?_ (fun i ↦ ?_) i
              · simpa only [Fin.snoc_last] using ModelsOfSetTheory.DfbF.proj _
              · simpa only [Fin.snoc_castSucc] using DfbF.const (Set.mem_univ _)
            · refine iff_of_eq (congrArg (fun xs ↦ Forces P le φ _ xs _) (funext fun i ↦ ?_))
              refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
          exact .or (hdef φ.all _ _) (.ex (.and (dfb_IsName (Set.mem_univ _) (.proj _))
            (.not (.ex (.and (dfb_Le (Set.mem_univ _) (Set.mem_univ _) (.proj _) (.proj _)) h1)))))) hp₀ (by
          intro q hq
          by_cases h : Forces P le φ.all (fun i ↦ (v i).1) (fun i ↦ (xs i).1) q
          · exact ⟨q, hg.le_refl hq.1, .inl h⟩
          · obtain ⟨a, ha⟩ := not_forall.1 h
            -- by part (b)
            have : ¬ DenseBelow P le (Forces P le φ (fun i ↦ (v i).1)
              (Fin.snoc (fun i ↦ (xs i).1) a.1)) q := fun h ↦ ha (dense hg φ _ _ hq.1 h)
            simp only [DenseBelow, not_forall] at this
            obtain ⟨r, hr, h'⟩ := this
            exact ⟨r, hr, .inr ⟨a.1, a.2, h'⟩⟩)
      · exact ⟨p, hp, h'⟩
      · obtain ⟨p', hp', h3⟩ := (hs ⟨a, ha⟩).1 (h _)
        obtain ⟨r, -, h4, h5⟩ := hG.directed p p' hp hp'
        exact absurd ⟨r, h4, mono hg φ _ _ h3 h5⟩ h'
    · rintro ⟨p, hp, h⟩ ⟨x, hx⟩
      obtain ⟨a, rfl⟩ := mem_range.1 hx
      exact (hs a).2 ⟨p, hp, h a⟩

omit hG in
/-- `logic.forcing.theorem.proof`. The forcing theorem over a transitive set `M` in which the
axioms of ZF are true: the clauses of the definition, definability in `(M, ∈)` by a formula with
the variables `p, a_1, …, a_m, P, ≤`, the two claims of part (b), and truth. -/
theorem forcing_theorem :
    -- the clauses of the definition
    ((∀ a b p : M, EqF P le a b p ↔ ∀ c : M, (∃ s : M, (pr c s).1 ∈ a.1 ∨ (pr c s).1 ∈ b.1) →
        ∀ q, Le P le q p → (MemF P le c a q ↔ MemF P le c b q)) ∧
      (∀ a b p : M, MemF P le a b p ↔ ∀ q, Le P le q p → ∃ r, Le P le r q ∧
        ∃ c s : M, (pr c s).1 ∈ b.1 ∧ Le P le r s ∧ EqF P le a c r) ∧
      ∀ (m n : ℕ) (φ ψ : Language.set.BoundedFormula (Fin m) n) (v : Fin m → M) (xs : Fin n → M)
        (p : M), p.1 ∈ P.1 →
        (Forces P le (∼φ) v xs p ↔ ¬ ∃ q, Le P le q p ∧ Forces P le φ v xs q) ∧
        (Forces P le (φ ⊓ ψ) v xs p ↔ Forces P le φ v xs p ∧ Forces P le ψ v xs p)) ∧
    (∀ (m n : ℕ) (φ : Language.set.BoundedFormula (Fin m) (n + 1)) (v : Fin m → M)
        (xs : Fin n → M) (p : M),
        Forces P le φ.all v xs p ↔ ∀ a : Nm P, Forces P le φ v (Fin.snoc xs a.1) p) ∧
    -- (a)
    (∀ (m : ℕ) (φ : Language.set.Formula (Fin m)), ∃ χ : Language.set.Formula (Fin m ⊕ Fin 3),
      ∀ (a : Fin m → Nm P) (p : M), p.1 ∈ P.1 →
        (χ.Realize (Sum.elim (fun i ↦ (a i).1) ![p, P, le]) ↔
          Forces P le φ (fun i ↦ (a i).1) default p)) ∧
    -- (b)
    (∀ (m : ℕ) (φ : Language.set.Formula (Fin m)) (a : Fin m → Nm P) (p : M), p.1 ∈ P.1 →
      (∀ q, Forces P le φ (fun i ↦ (a i).1) default p → Le P le q p →
        Forces P le φ (fun i ↦ (a i).1) default q) ∧
      ((∀ q, Le P le q p → ∃ r, Le P le r q ∧ Forces P le φ (fun i ↦ (a i).1) default r) →
        Forces P le φ (fun i ↦ (a i).1) default p)) ∧
    -- (c)
    ∀ G : ZFSet.{u}, Generic P le G → ∀ (m : ℕ) (φ : Language.set.Formula (Fin m))
      (a : Fin m → Nm P), φ.Realize (fun i ↦ vl G (a i)) ↔
        ∃ p : M, p.1 ∈ G ∧ Forces P le φ (fun i ↦ (a i).1) default p := by
  refine ⟨⟨fun a b p ↦ eqF_iff, fun a b p ↦ Iff.rfl, fun m n φ ψ v xs p hp ↦
    ⟨forces_not φ v xs p, forces_and hg φ ψ v xs hp⟩⟩, fun _ _ _ _ _ _ ↦ Iff.rfl,
    fun m φ ↦ ?_, fun m φ a p hp ↦ ⟨fun q ↦ mono hg φ _ _, dense hg φ _ _ hp⟩, fun G hG m φ a ↦ ?_⟩
  · have h := dfb_Forces (A := {P, le}) (P := P) (le := le) (by simp) (by simp) φ
      (γ := Fin m ⊕ Unit) (fun i w ↦ w (Sum.inl i)) (fun i _ ↦ (i.elim0 : M))
      (fun w ↦ w (Sum.inr ())) (fun i ↦ .proj _) (fun i ↦ i.elim0) (.proj _)
    obtain ⟨χ, hχ⟩ := Set.definable_iff_exists_formula_sum.1 h
    classical
    refine ⟨χ.relabel (Sum.elim (fun x : ({P, le} : Set M) ↦ if x.1 = P then .inr 1 else .inr 2)
      (Sum.elim (fun i ↦ .inl i) fun _ ↦ .inr 0)), fun a p _ ↦ ?_⟩
    have h1 := Set.ext_iff.1 hχ (Sum.elim (fun i ↦ (a i).1) fun _ ↦ p)
    simp only [Set.mem_ofPred_eq, Sum.elim_inl, Sum.elim_inr] at h1
    rw [Formula.realize_relabel, Subsingleton.elim (default : Fin 0 → M) fun i ↦ i.elim0, h1]
    refine iff_of_eq (congrArg χ.Realize (funext fun i ↦ ?_))
    rcases i with ⟨x, rfl | hx⟩ | i | i
    · simp
    · obtain rfl : x = le := hx
      by_cases e : x = P <;> simp [e]
    · rfl
    · rfl
  · have := truth hg hG φ a (fun i ↦ i.elim0)
    rw [Formula.Realize, Subsingleton.elim (default : Fin 0 → Ext P G) fun i ↦ vl G i.elim0, this,
      Subsingleton.elim (default : Fin 0 → M) fun i ↦ (i.elim0 : Nm P).1]

end Order

end Arche.Lessons.ModelsOfSetTheory.ForcingTheorem
