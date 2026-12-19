import Arche.Lessons.Category.Transposes

/-!
Certificates for names of arrows, Lawvere's fixed point theorem, Cantor's theorem for functions and the
diagonal scheme (issue 509). In Lean, `f ≫ g` is the prose `g ∘ f`. Mathlib's
`Function.exists_fixed_point_of_surjective` and `Function.cantor_surjective` are not used.
-/

set_option autoImplicit false

namespace Arche.Lessons.Category.FixedPoints

open CategoryTheory Arche.PairCodes Arche.Lessons.Category.Universal IsomorphismRules ProductArrows
  TerminalObjects Transposes PointsAndProbes

universe v u w

section General

variable {C : Type u} [Category.{v} C] {c : Choice C} {A K E T : C} {ev : c.prod E A ⟶ K}

/-- cat.transpose.name-value.proof. That `T` is terminal is not used. -/
theorem nameValue (hE : IsExp c ev) (f : A ⟶ K) (x : T ⟶ A) :
    pairing (c.binary E A) (name T hE f) x ≫ ev = x ≫ f := by
  -- Step 1. Take the name out of the pair.
  have split : pairing (c.binary T A) (𝟙 T) x ≫ cross c (name T hE f) A =
      pairing (c.binary E A) (name T hE f) x := by
    rw [cross, timesAfterPair, Category.id_comp, Category.comp_id]
  -- Step 2. The definition of the name.
  have value : cross c (name T hE f) A ≫ ev = c.snd T A ≫ f := flat_sharp hE _
  -- Step 3.
  calc
    pairing (c.binary E A) (name T hE f) x ≫ ev =
        pairing (c.binary T A) (𝟙 T) x ≫ cross c (name T hE f) A ≫ ev := by
      rw [← split, Category.assoc]
    _ = pairing (c.binary T A) (𝟙 T) x ≫ c.snd T A ≫ f := by rw [value]
    _ = x ≫ f := by rw [← Category.assoc, pairing_snd]

/-- cat.transpose.fixed-point.proof, with the last remark: it is enough that `φ` reaches the name of the
one arrow `f`. -/
theorem fixedPointOf (hE : IsExp c ev) (φ : A ⟶ E) (j : K ⟶ K) {dA : A ⟶ c.prod A A}
    (hd : dA = diagonal (c.binary A A)) (a : T ⟶ A)
    (label : a ≫ φ = name T hE (dA ≫ flat ev φ ≫ j)) :
    ∃ k : T ⟶ K, k = pairing (c.binary A A) a a ≫ flat ev φ ∧ k ≫ j = k := by
  -- Step 1. The changed diagonal.
  let f : A ⟶ K := dA ≫ flat ev φ ≫ j
  -- Step 3. By the definition of f.
  have first : a ≫ f = (pairing (c.binary A A) a a ≫ flat ev φ) ≫ j := by
    calc
      a ≫ f = (a ≫ diagonal (c.binary A A)) ≫ flat ev φ ≫ j := by rw [← hd, Category.assoc]
      _ = pairing (c.binary A A) a a ≫ flat ev φ ≫ j := by rw [(diagonalLaws (c.binary A A)).1 a]
      _ = _ := (Category.assoc _ _ _).symm
  -- Step 4. By the label.
  have second : a ≫ f = pairing (c.binary A A) a a ≫ flat ev φ := by
    calc
      a ≫ f = pairing (c.binary E A) (name T hE f) a ≫ ev := (nameValue hE f a).symm
      _ = pairing (c.binary E A) (a ≫ φ) a ≫ ev := by rw [label]
      _ = (pairing (c.binary A A) a a ≫ cross c φ A) ≫ ev := by
        rw [cross, timesAfterPair, Category.comp_id]
      _ = pairing (c.binary A A) a a ≫ flat ev φ := Category.assoc _ _ _
  -- Step 5.
  exact ⟨_, rfl, first.symm.trans second⟩

/-- cat.transpose.fixed-point.proof. -/
theorem fixedPoint (hE : IsExp c ev) (φ : A ⟶ E) (onto : PointSurjective T φ) (j : K ⟶ K) :
    ∃ k : T ⟶ K, k ≫ j = k := by
  -- Step 2. The changed diagonal has a label.
  obtain ⟨a, label⟩ := onto (name T hE (diagonal (c.binary A A) ≫ flat ev φ ≫ j))
  obtain ⟨k, _, hk⟩ := fixedPointOf hE φ j rfl a label
  exact ⟨k, hk⟩

/-- cat.transpose.fixed-point, the sentence on Cartesian closed categories, for any exponential of `K`
by `A` with any product as source of evaluation. -/
theorem fixedPointClosed (hC : CartesianClosed C) {Q : C} {q₁ : Q ⟶ E} {q₂ : Q ⟶ A} {e : Q ⟶ K}
    (H : Exponential q₁ q₂ e) (φ : A ⟶ E) (onto : PointSurjective T φ) (j : K ⟶ K) :
    ∃ k : T ⟶ K, k ≫ j = k := by
  obtain ⟨c⟩ := chosen (FiniteProducts.finiteProducts.{v, u, 0}.2.2.2.mp hC.1).2
  obtain ⟨_, _, _, hE⟩ := ofExponential c H
  exact fixedPoint hE φ onto j

/-- cat.transpose.fixed-point, the case in which the hypothesis holds. -/
theorem hypothesisHolds (hT : Terminal T) {e : c.prod E A ⟶ T} (hE : IsExp c e) (x : T ⟶ A) :
    Nonempty (E ≅ T) ∧ ∀ φ : A ⟶ E, PointSurjective T φ := by
  obtain ⟨i⟩ := ((trivialExponentials c hT).1 A).2 hE
  have terminal : Terminal E := ((closedUnderIso i.symm).2.1 hT).1
  exact ⟨⟨i⟩, fun φ y => ⟨x, sameInto terminal _ _⟩⟩

/-- cat.transpose.fixed-point, the statement with its two remarks. -/
theorem lawvere (c : Choice C) (hT : Terminal T) :
    (∀ {A K E : C} {ev : c.prod E A ⟶ K}, IsExp c ev → ∀ φ : A ⟶ E, PointSurjective T φ →
      ∀ j : K ⟶ K, ∃ k : T ⟶ K, k ≫ j = k) ∧
    (∀ {A K E : C} {ev : c.prod E A ⟶ K}, IsExp c ev → ∀ j : K ⟶ K, (∀ k : T ⟶ K, k ≫ j ≠ k) →
      ¬ ∃ φ : A ⟶ E, PointSurjective T φ) ∧
    ∀ {A E : C} {e : c.prod E A ⟶ T}, IsExp c e → (T ⟶ A) →
      Nonempty (E ≅ T) ∧ ∀ φ : A ⟶ E, PointSurjective T φ := by
  refine ⟨fun hE φ onto j => fixedPoint hE φ onto j, fun hE j moves => ?_,
    fun hE x => hypothesisHolds hT hE x⟩
  rintro ⟨φ, onto⟩
  obtain ⟨k, hk⟩ := fixedPoint hE φ onto j
  exact moves k hk

end General

/-- cat.transpose.name-value, in sets: the pair on the left picks `(f, x)`, and its value is `f(x)`. -/
theorem setNameValue {A K : Type u} (f : A ⟶ K) (x : A) :
    let one : Type u := PUnit.{u+1}
    pairing (setBinary (A → K) A) (name one (setExp A K) f) (pick one x) PUnit.unit = ((f : A → K), x) ∧
    (pairing (setBinary (A → K) A) (name one (setExp A K) f) (pick one x) ≫ setEv A K) PUnit.unit =
      f x := by
  intro one
  refine ⟨(setPairing _ _ _).trans (Prod.ext (setName f) rfl), ?_⟩
  exact types_congr_hom (nameValue (setExp A K) f (pick one x)) PUnit.unit

/-- x.cat.transpose.name-value.solution, parts (a) and (b). -/
theorem nameValueSolution :
    (∀ {C : Type u} [Category.{v} C] (c : Choice C) {A K E T : C} {ev : c.prod E A ⟶ K}
      (hE : IsExp c ev) (f : A ⟶ K) (x : T ⟶ A),
      pairing (c.binary E A) (name T hE f) x ≫ ev = x ≫ f) ∧
    ∀ {A K : Type u} (f : A ⟶ K) (x : A),
      (pairing (setBinary (A → K) A) (name PUnit.{u+1} (setExp A K) f) (pick PUnit.{u+1} x) ≫
        setEv A K) PUnit.unit = f x := by
  refine ⟨?_, fun f x => (setNameValue f x).2⟩
  intro C _ c A K E T ev hE f x
  -- What it means to be the transpose.
  have equation : cross c (name T hE f) A ≫ ev = c.snd T A ≫ f := flat_sharp hE _
  -- Compose with ⟨1, x⟩ on both sides.
  have composed : pairing (c.binary T A) (𝟙 T) x ≫ cross c (name T hE f) A ≫ ev =
      pairing (c.binary T A) (𝟙 T) x ≫ c.snd T A ≫ f := by rw [equation]
  have right : pairing (c.binary T A) (𝟙 T) x ≫ c.snd T A ≫ f = x ≫ f := by
    rw [← Category.assoc, pairing_snd]
  have left : pairing (c.binary T A) (𝟙 T) x ≫ cross c (name T hE f) A ≫ ev =
      pairing (c.binary E A) (name T hE f) x ≫ ev := by
    rw [← Category.assoc, cross, timesAfterPair, Category.id_comp, Category.comp_id]
  exact left.symm.trans (composed.trans right)

/-! ### Cantor's theorem -/

section Cantor

open Classical in
/-- cat.transpose.cantor, clause 1. The function `j`. -/
noncomputable def move {K : Type v} (k₀ k₁ : K) (k : K) : K := if k = k₀ then k₁ else k₀

/-- cat.transpose.cantor.proof, step 1. -/
theorem move_ne {K : Type v} {k₀ k₁ : K} (different : k₀ ≠ k₁) (k : K) : move k₀ k₁ k ≠ k := by
  unfold move
  split
  · rename_i h
    rw [h]
    exact different.symm
  · rename_i h
    exact fun same => h same.symm

/-- cat.transpose.cantor.proof, step 2, for two sets of one universe. -/
theorem cantorSmall {A K : Type u} {k₀ k₁ : K} (different : k₀ ≠ k₁) (φ : A → A → K) :
    ¬ Function.Surjective φ := by
  intro onto
  let one : Type u := PUnit.{u+1}
  -- A surjective function is point-surjective.
  have reaches : PointSurjective one ((↾φ) : A ⟶ (A → K)) :=
    ((sets (T := one) (t := PUnit.unit) (fun _ => rfl)).2.2.2.2 ((↾φ) : A ⟶ (A → K))).2.2.1.mpr onto
  -- The fixed point theorem.
  obtain ⟨k, hk⟩ := fixedPoint (setExp A K) ((↾φ) : A ⟶ (A → K)) reaches (↾(move k₀ k₁))
  exact move_ne different (k PUnit.unit) (types_congr_hom hk PUnit.unit)

/-- cat.transpose.cantor.proof, step 2, for sets of any two universes. Copies of both are taken in a
common universe. -/
theorem cantorFunctions {A : Type u} {K : Type v} {k₀ k₁ : K} (different : k₀ ≠ k₁) (φ : A → A → K) :
    ¬ Function.Surjective φ := by
  intro onto
  let φ' : ULift.{v} A → ULift.{v} A → ULift.{u} K := fun a b => ⟨φ a.down b.down⟩
  refine cantorSmall (k₀ := (⟨k₀⟩ : ULift.{u} K)) (k₁ := ⟨k₁⟩)
    (fun h => different (congrArg ULift.down h)) φ' fun s => ?_
  obtain ⟨a, ha⟩ := onto fun b => (s ⟨b⟩).down
  exact ⟨⟨a⟩, funext fun b => congrArg ULift.up (congrFun ha b.down)⟩

open Classical in
/-- cat.transpose.cantor.proof, step 3. `true` is yes. The two rules undo each other. -/
noncomputable def answers (A : Type u) : Set A ≃ (A → Bool) where
  toFun S a := decide (a ∈ S)
  invFun f := {a | f a = true}
  left_inv S := Set.ext fun a => by simp
  right_inv f := funext fun a => by simp

/-- cat.transpose.cantor.proof, all steps, the argument without arrows, and the small cases. -/
theorem cantor :
    -- 1. The function j.
    (∀ {K : Type v} {k₀ k₁ : K}, k₀ ≠ k₁ → move k₀ k₁ k₀ = k₁ ∧ (∀ k, k ≠ k₀ → move k₀ k₁ k = k₀) ∧
      ∀ k, move k₀ k₁ k ≠ k) ∧
    -- 2. Functions.
    (∀ (A : Type u) (K : Type v), (∃ k₀ k₁ : K, k₀ ≠ k₁) → ∀ φ : A → A → K, ¬ Function.Surjective φ) ∧
    -- 3. Subsets.
    (∀ (A : Type u) (φ : A → Set A), ¬ Function.Surjective φ) ∧
    -- The argument without arrows.
    (∀ {A : Type u} {K : Type v} (φ : A → A → K) (j : K → K), (∀ k, j k ≠ k) →
      ∀ a, (fun b => j (φ b b)) ≠ φ a) ∧
    (∀ {A : Type u} (φ : A → Set A) (a : A), {b | b ∉ φ b} ≠ φ a) ∧
    -- One member, no label, no member.
    (∀ (A : Type u) (K : Type v), (∃! _k : K, True) → (∃! _f : A → K, True) ∧
      (Nonempty A → ∀ φ : A → A → K, Function.Surjective φ)) ∧
    (∀ (A : Type u) (K : Type v), IsEmpty A → (∃! _f : A → K, True) ∧
      ∀ φ : A → A → K, ¬ Function.Surjective φ) ∧
    ∀ (A : Type u) (K : Type v), IsEmpty K → Nonempty A → IsEmpty (A → K) ∧ IsEmpty (A → A → K) := by
  refine ⟨fun h => ⟨ite_eq_left rfl, fun k hk => ite_eq_right hk, move_ne h⟩,
    fun A K ⟨_, _, h⟩ => cantorFunctions h, fun A φ onto => ?_, fun φ j moves a same => ?_,
    fun φ a same => ?_, fun A K ⟨k, _, only⟩ => ?_, fun A K none => ?_, fun A K none ⟨a⟩ => ?_⟩
  · exact cantorFunctions Bool.false_ne_true (answers A ∘ φ) ((answers A).surjective.comp onto)
  · exact moves _ (congrFun same a)
  · have both : a ∉ φ a ↔ a ∈ φ a := Set.ext_iff.mp same a
    exact (fun h : a ∉ φ a => h (both.mp h)) fun h => both.mpr h h
  · have all (f g : A → K) : f = g := funext fun a => (only _ trivial).trans (only _ trivial).symm
    exact ⟨⟨fun _ => k, trivial, fun _ _ => all _ _⟩, fun ⟨a⟩ φ s => ⟨a, all _ _⟩⟩
  · exact ⟨⟨fun a => none.elim a, trivial, fun _ _ => funext fun a => none.elim a⟩,
      fun φ onto => none.elim (onto fun a => none.elim a).choose⟩
  · exact ⟨⟨fun f => none.elim (f a)⟩, ⟨fun f => none.elim (f a a)⟩⟩

end Cantor

/-! ### The diagonal scheme -/

section Scheme

variable {T : Type u} {K : Type v}

/-- cat.transpose.diagonal-scheme. `s` is the row `t₀` of the table `r`. -/
def IsRow (r : T × T → K) (s : T → K) (t₀ : T) : Prop := ∀ t, s t = r (t₀, t)

/-- cat.transpose.diagonal-scheme.proof, step 1. -/
theorem rowFixed (r : T × T → K) (j : K → K) {t₀ : T} (row : IsRow r (fun t => j (r (t, t))) t₀) :
    j (r (t₀, t₀)) = r (t₀, t₀) := row t₀

/-- cat.transpose.diagonal-scheme.proof, steps 1–3, and the comparison with Lawvere's theorem. -/
theorem scheme :
    (∀ (T : Type u) (K : Type v) (r : T × T → K) (j : K → K),
      (∀ t₀, IsRow r (fun t => j (r (t, t))) t₀ → j (r (t₀, t₀)) = r (t₀, t₀)) ∧
      ((∀ k, j k ≠ k) → ¬ ∃ t₀, IsRow r (fun t => j (r (t, t))) t₀)) ∧
    (∀ (T : Type u) (K : Type v) (r : T × T → K), (∀ s : T → K, ∃ t₀, IsRow r s t₀) →
      ∀ j : K → K, ∃ k, j k = k) ∧
    ∀ {T K : Type u} (φ : T ⟶ (T → K)) (s : T → K) (t₀ : T),
      IsRow (fun p : T × T => flat (setEv T K) φ p) s t₀ ↔ s = φ t₀ := by
  refine ⟨fun T K r j => ⟨fun t₀ => rowFixed r j, fun moves ⟨t₀, row⟩ => moves _ (rowFixed r j row)⟩,
    fun T K r all j => ?_, fun φ s t₀ => ⟨fun row => ?_, fun h t => ?_⟩⟩
  · obtain ⟨t₀, row⟩ := all fun t => j (r (t, t))
    exact ⟨_, rowFixed r j row⟩
  · exact funext fun t => (row t).trans (setFlat φ t₀ t)
  · rw [h]
    exact (setFlat φ t₀ t).symm

/-- cat.transpose.diagonal-uses, the parts that follow from the scheme alone: the paragraph on Cantor,
and that no row of a table of truth values is the changed diagonal. -/
theorem uses :
    (∀ {A : Type u} (S : A → Set A), ¬ ∃ a, S a = {b | b ∉ S b}) ∧
    ∀ {T : Type u} (r : T × T → Prop), ¬ ∃ φ, ∀ ψ, r (φ, ψ) ↔ ¬ r (ψ, ψ) := by
  have moves (p : Prop) : (¬ p) ≠ p := fun h => by
    have n : ¬ p := fun hp => (h.mpr hp) hp
    exact n (h.mp n)
  have table (T : Type u) (r : T × T → Prop) : ¬ ∃ φ, ∀ ψ, r (φ, ψ) ↔ ¬ r (ψ, ψ) := by
    rintro ⟨φ, h⟩
    exact (scheme.{0, u}.1 T Prop r Not).2 moves ⟨φ, fun ψ => (propext (h ψ)).symm⟩
  refine ⟨fun {A} S ⟨a, ha⟩ => table A (fun p => p.2 ∈ S p.1) ⟨a, fun b => ?_⟩, fun r => table _ r⟩
  exact Set.ext_iff.mp ha b

end Scheme

end Arche.Lessons.Category.FixedPoints
