import Arche.Lessons.Modal.Bisimulation
import Arche.Lessons.Modal.Correspondence
import Arche.Lessons.Modal.Finite
import Mathlib.Data.Fintype.List

/-! The logic GL, finite transitive frames in which no state sees itself, and finite trees. -/

namespace Arche.Lessons.Modal.Provability
open Basic Fm Types Modal.Finite Bisimulation

universe u v
variable {α : Type u} {Φ : Finset (Fm α)} {A B : Fm α} {W : Type v}

/-- Transitive frames in which no state sees itself. -/
structure Strict (R : W → W → Prop) : Prop where
  trans : ∀ a b c, R a b → R b c → R a c
  irrefl : ∀ a, ¬ R a a

/-- A tree with the root `r`, as defined in the atom. -/
structure IsTree (R : W → W → Prop) (r : W) : Prop extends Strict R where
  root : ∀ w, w ≠ r → R r w
  comparable : ∀ u v w, u ≠ v → R u w → R v w → R u v ∨ R v u

/-! ### Step 1 -/

lemma Strict.noWalk [_root_.Finite W] {R : W → W → Prop} (h : Strict R) :
    Correspondence.NoWalk R := by
  rintro ⟨w, hw⟩
  have far : ∀ i k, R (w i) (w (i + k + 1)) := by
    intro i k
    induction k with
    | zero => exact hw i
    | succ k ih => exact h.trans _ _ _ ih (hw _)
  -- the sequence contains a state twice
  obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite w
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm (by omega)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
  exact h.irrefl _ (e ▸ far i k)

/-- Step 1. -/
lemma GL_valid [_root_.Finite W] {R : W → W → Prop} (h : Strict R) (m : A ∈ (GLogic : Set (Fm α))) :
    Valid R A :=
  GL_subset (valid_normal R)
    (Correspondence.instance_valid R (Correspondence.loeb_valid R () h.trans h.noWalk)) m

/-! ### Step 2 -/

/-- Step 2. -/
lemma GL_four (B : Fm α) : imp (box B) (box (box B)) ∈ (GLogic : Set (Fm α)) := by
  have h : IsNormal (GLogic : Set (Fm α)) := GL_normal
  let D := and B (box B)
  have h1 : imp (box D) (box B) ∈ (GLogic : Set (Fm α)) :=
    h.box_mono (h.taut fun e b => by simp only [D, eval_imp, eval_and]; tauto)
  have h2 : imp B (imp (box D) D) ∈ (GLogic : Set (Fm α)) := h.cons1 h1 fun e b x => by
    simp only [D, eval_imp, eval_and] at *; tauto
  have h3 : imp (box B) (box D) ∈ (GLogic : Set (Fm α)) := h.trans (h.box_mono h2) (GL_loeb D)
  have h4 : imp (box D) (box (box B)) ∈ (GLogic : Set (Fm α)) :=
    h.box_mono (h.taut fun e b => by simp only [D, eval_imp, eval_and]; tauto)
  exact h.trans h3 h4

/-! ### Step 3 -/

/-- The relation for `GL`: the boxes of `Δ` are kept, what they say holds, and there is a new
one. -/
def SeesGL (Δ Θ : States (GLogic : Set (Fm α)) Φ) : Prop :=
  (∀ E, box E ∈ Δ.1 → box E ∈ Θ.1 ∧ E ∈ Θ.1) ∧ ∃ E, box E ∈ Θ.1 ∧ box E ∉ Δ.1

lemma seesGL_strict : Strict (SeesGL (Φ := Φ)) where
  trans _ _ _ r s := ⟨fun E m => s.1 E (r.1 E m).1, by
    obtain ⟨E, m, n⟩ := r.2
    exact ⟨E, (s.1 E m).1, n⟩⟩
  irrefl _ r := by
    obtain ⟨E, m, n⟩ := r.2
    exact n m

/-- The conjunction of all `□E ∧ E` for `E` in a list. -/
def kept (l : List (Fm α)) : Fm α := conj (l.map fun E => and (box E) E)

/-- By Step 2, `□E₁ ∧ … ∧ □Eₘ → □C` for the conjunction `C` of all `□E ∧ E`. -/
lemma box_kept (l : List (Fm α)) : imp (conj (l.map box)) (box (kept l)) ∈ (GLogic : Set (Fm α)) := by
  have h : IsNormal (GLogic : Set (Fm α)) := GL_normal
  induction l with
  | nil => exact h.cons1 h.box_top fun _ _ x _ => x
  | cons E l ih =>
    have h1 : imp (box E) (box (and (box E) E)) ∈ (GLogic : Set (Fm α)) :=
      h.cons2 (GL_four E) (h.box_and (box E) E) fun e b x y => by
        simp only [eval_imp, eval_and] at *; tauto
    have h2 := h.box_and (and (box E) E) (kept l)
    refine h.cons [_, _, _] (by simpa using ⟨ih, h1, h2⟩) fun e b x => ?_
    have x1 := x _ (.head _)
    have x2 := x _ (.tail _ (.head _))
    have x3 := x _ (.tail _ (.tail _ (.head _)))
    simp only [kept, List.map_cons, conj, eval_imp, eval_and] at *
    tauto

/-- Step 3. -/
lemma truth_GL (cl : Closed Φ) :
    ∀ B ∈ Φ, ∀ Δ, Truth (SeesGL (Φ := Φ)) val Δ B ↔ B ∈ Δ.1 := by
  have h : IsNormal (GLogic : Set (Fm α)) := GL_normal
  refine truth_of_box h cl _ (fun Δ Θ B _ m r => (r.1 B m).2) fun Δ B m n => ?_
  let C := kept (under Φ Δ.1)
  let D := imp (box B) B
  have c : imp (chi Φ Δ.1) (box C) ∈ (GLogic : Set (Fm α)) :=
    h.trans (chi_under h cl Δ.2.1) (box_kept _)
  have d : imp (chi Φ Δ.1) (box D) ∉ (GLogic : Set (Fm α)) := fun k =>
    n ((mem_iff h Δ.2 m).mpr (h.trans k (GL_loeb B)))
  obtain ⟨Θ, t, k⟩ := exists_seen h Φ Δ.1 c d
  have k' : Consistent GLogic (and (chi Φ Θ) (and C (neg D))) := fun n => k (h.cons1 n fun e b x => by
    simp only [eval_neg, eval_and] at *; tauto)
  have both : ∀ E, box E ∈ Δ.1 → imp C (and (box E) E) ∈ (GLogic : Set (Fm α)) := fun E e =>
    conj_imp h (List.mem_map.mpr ⟨E, (mem_under cl Δ.2.1).mpr e, rfl⟩)
  refine ⟨⟨Θ, t⟩, ⟨fun E e => ⟨?_, ?_⟩, B, ?_, n⟩, ?_⟩
  · exact mem_of_consistent h k' (Δ.2.1 e) (h.cons1 (both E e) fun e b x => by
      simp only [eval_imp, eval_neg, eval_and] at *; tauto)
  · exact mem_of_consistent h k' (cl.box (Δ.2.1 e)) (h.cons1 (both E e) fun e b x => by
      simp only [eval_imp, eval_neg, eval_and] at *; tauto)
  · exact mem_of_consistent h k' m (h.taut fun e b => by
      simp only [D, eval_imp, eval_neg, eval_and]; tauto)
  · exact notMem_of_consistent h k' (h.taut fun e b => by
      simp only [D, eval_imp, eval_neg, eval_and]; tauto)

/-! ### Step 4 -/

/-- The walks `(w₀, …, wₘ)` with `w₀ = w`; the list holds `w₁, …, wₘ`. -/
def Walk (R : W → W → Prop) (w : W) : Type v := {t : List W // List.IsChain R (w :: t)}

namespace Walk
variable {R : W → W → Prop} {w : W}

/-- The last member of a walk. -/
def last (s : Walk R w) : W := (w :: s.1).getLast (List.cons_ne_nil _ _)

/-- `s` is a proper initial part of `s'`. -/
def Lt (s s' : Walk R w) : Prop := s.1 <+: s'.1 ∧ s.1 ≠ s'.1

/-- By transitivity each member sees all later ones. -/
lemma pairwise (h : Strict R) (s : Walk R w) : (w :: s.1).Pairwise R :=
  haveI : IsTrans W R := ⟨h.trans⟩
  List.isChain_iff_pairwise.mp s.2

/-- The members of a walk are different, so there are finitely many walks. -/
lemma finite [_root_.Finite W] (h : Strict R) : _root_.Finite (Walk R w) := by
  classical
  have := Fintype.ofFinite W
  have nd : ∀ s : Walk R w, s.1.Nodup := fun s =>
    ((s.pairwise h).imp fun {a b} r => by rintro rfl; exact h.irrefl _ r).of_cons
  exact Finite.of_injective (β := {l : List W // l.Nodup}) (fun s => ⟨s.1, nd s⟩)
    fun s s' e => Subtype.ext (by simpa using e)

/-- The walk with only one member. -/
def start (R : W → W → Prop) (w : W) : Walk R w := ⟨[], List.isChain_singleton w⟩

lemma tree : IsTree (Lt (R := R) (w := w)) (start R w) where
  trans a b c r s := ⟨r.1.trans s.1, fun e =>
    r.2 (r.1.eq_of_length_le (by rw [e]; exact s.1.length_le))⟩
  irrefl _ r := r.2 rfl
  root s n := ⟨List.nil_prefix, fun e => n (Subtype.ext e.symm)⟩
  comparable a b c n r s := by
    have n' : a.1 ≠ b.1 := fun e => n (Subtype.ext e)
    exact (List.prefix_or_prefix_of_prefix r.1 s.1).imp (⟨·, n'⟩) (⟨·, n'.symm⟩)

/-- The last member of `s` sees that of `s'`, if `s < s'`. -/
lemma last_sees (h : Strict R) {s s' : Walk R w} (r : Lt s s') : R s.last s'.last := by
  obtain ⟨⟨u, e⟩, n⟩ := r
  have ne : u ≠ [] := by rintro rfl; exact n (by simpa using e)
  have p := s'.pairwise h
  have l : s'.last = u.getLast ne := by
    simp only [last, ← e, ← List.cons_append]
    exact List.getLast_append_of_ne_nil _ ne
  rw [← e, ← List.cons_append, List.pairwise_append] at p
  rw [l]
  exact p.2.2 _ (List.getLast_mem _) _ (List.getLast_mem _)

/-- If the last member of `s` sees `v`, then `s` followed by `v` is a walk. -/
lemma extend_walk (s : Walk R w) {v : W} (r : R s.last v) : ∃ s', Lt s s' ∧ s'.last = v := by
  refine ⟨⟨s.1 ++ [v], ?_⟩, ⟨⟨[v], rfl⟩, by simp⟩, ?_⟩
  · rw [← List.cons_append, List.isChain_append]
    refine ⟨s.2, List.isChain_singleton v, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)] at hx
    simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at hx hy
    subst hx; subst hy; exact r
  · simp only [last, ← List.cons_append]
    exact List.getLast_append_singleton _

/-- A walk and its last member are related by a bisimulation. -/
lemma bisim (h : Strict R) (V : α → Set W) :
    IsBisimulation (Lt (R := R) (w := w)) (fun p => {s | s.last ∈ V p}) R V
      (fun s v => s.last = v) where
  atom := by rintro s _ rfl p; exact Iff.rfl
  forth := by rintro s _ rfl s' r; exact ⟨_, last_sees h r, rfl⟩
  back := by rintro s _ rfl v r; exact extend_walk s r
end Walk

/-- Step 4. -/
lemma exists_tree [_root_.Finite W] {R : W → W → Prop} (h : Strict R) (V : α → Set W) (w : W) :
    ∃ (T : Type v) (S : T → T → Prop) (r : T) (U : α → Set T), _root_.Finite T ∧ IsTree S r ∧
      ∀ A : Fm α, Truth S U r A ↔ Truth R V w A :=
  ⟨Walk R w, Walk.Lt, Walk.start R w, _, Walk.finite h, Walk.tree, fun A =>
    (bisimulation _ _ _ _).1 _ _ ⟨_, Walk.bisim h V, rfl⟩ A⟩

/-! ### Step 5 -/

variable [DecidableEq α]

/-- Step 5: the four conditions are equivalent. -/
theorem equivalent (A : Fm α) :
    [A ∈ (GLogic : Set (Fm α)),
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop), Strict R → Valid R A,
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop), Strict R →
        Nat.card W ≤ 2 ^ (parts A).card → Valid R A,
      ∀ (W : Type u) [_root_.Finite W] (R : W → W → Prop) (r : W), IsTree R r →
        ∀ V : α → Set W, Truth R V r A].TFAE := by
  tfae_have 1 → 2 := fun h W _ _ R s => GL_valid s h
  tfae_have 2 → 3 := fun h W _ _ R s _ => h W R s
  tfae_have 3 → 1 := by
    intro h
    by_contra n
    obtain ⟨Δ, a⟩ := exists_without GL_normal (parts A) n
    have : Nonempty (States GLogic (parts A)) := ⟨Δ⟩
    obtain ⟨f, c⟩ := states_finite GLogic (parts A)
    exact a ((truth_GL (parts_closed A) A (self_mem_parts A) Δ).mp
      (h _ SeesGL seesGL_strict c val Δ))
  tfae_have 2 → 4 := fun h W _ R r t V =>
    have : Nonempty W := ⟨r⟩
    h W R t.toStrict V r
  tfae_have 4 → 2 := by
    intro h W _ _ R s V w
    obtain ⟨T, S, r, U, f, t, e⟩ := exists_tree s V w
    exact (e A).mp (h T S r t U)
  tfae_finish

/-- The test whether a relation on `0, …, k - 1` is transitive and no state sees itself. -/
def isStrict {k : ℕ} (R : Fin k → Fin k → Bool) : Bool :=
  decide ((∀ w, R w w = false) ∧ ∀ u v w, R u v = true → R v w = true → R u w = true)

/-- The search through all transitive frames on `0, …, k - 1` with `k ≤ 2 ^ n` in which no state
sees itself, and through the valuations of the variables in `A`. -/
def checkGL (A : Fm α) : Bool := decide (∀ k < 2 ^ (parts A).card + 1,
  ∀ (R : Fin k → Fin k → Bool) (V : vars A → Fin k → Bool) (w : Fin k), isStrict R = true →
    test R (extend A V) w A = true)

theorem checkGL_correct (A : Fm α) : checkGL A = true ↔ A ∈ (GLogic : Set (Fm α)) := by
  rw [checkGL, decide_eq_true_eq]
  constructor
  · intro h
    refine ((equivalent A).out 1 3).mpr ?_
    intro W _ _ R r c
    refine valid_of_test R A fun e S s V w => ?_
    refine h _ (Nat.lt_succ_of_le c) S V w (decide_eq_true ⟨fun w => ?_, fun a b c x y => ?_⟩)
    · refine Bool.eq_false_iff.mpr fun x => ?_
      exact r.irrefl (e.symm w) ((s _ _).mpr (by simpa using x))
    · have := (s (e.symm a) (e.symm c)).mp (r.trans _ (e.symm b) _
        ((s _ _).mpr (by simpa using x)) ((s _ _).mpr (by simpa using y)))
      simpa using this
  · intro h k _ R V w q
    obtain ⟨i, t⟩ := of_decide_eq_true q
    exact (test_iff _ _ _ _).mpr (GL_valid ⟨t, fun a => Bool.eq_false_iff.mp (i a)⟩ h _ w)

/-- Membership in `GL` is decidable, by the computable search `checkGL`. -/
instance decidableGL : DecidablePred (· ∈ (GLogic : Set (Fm α))) :=
  fun A => decidable_of_iff _ (checkGL_correct A)

/-- `logic.modal.provability.proof` (Segerberg): the equivalence of (a), (b), (c), (d), where the
number of parts of `A` is `(parts A).card`, and the decision procedure. -/
theorem provability (A : Fm α) :
    [A ∈ (GLogic : Set (Fm α)),
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop), Strict R → Valid R A,
      ∀ (W : Type u) [Nonempty W] [_root_.Finite W] (R : W → W → Prop), Strict R →
        Nat.card W ≤ 2 ^ (parts A).card → Valid R A,
      ∀ (W : Type u) [_root_.Finite W] (R : W → W → Prop) (r : W), IsTree R r →
        ∀ V : α → Set W, Truth R V r A].TFAE ∧
    (checkGL A = true ↔ A ∈ (GLogic : Set (Fm α))) :=
  ⟨equivalent A, checkGL_correct A⟩

end Arche.Lessons.Modal.Provability
