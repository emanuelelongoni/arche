import Arche.Lessons.Category.Cues

set_option autoImplicit false

namespace Arche.Lessons.Category.CharacteristicEqualiser

open Function
open Arche.Cues (Pulls yes row marked sameBits)

universe u v

/-- cat.cues.classifier.proof-equaliser, step 4. The leg to the singleton. -/
def bang (T : Type u) : T → Unit := fun _ => ()

/-- cat.cues.classifier.proof-equaliser, step 1. The constant yes row. -/
def allYes (X : Type u) : X → Bool := yes ∘ bang X

/-- cat.cues.classifier.proof-equaliser, steps 1–3. The fork and its universal property. -/
def Equalises {S X : Type u} {Y : Type v} (s : S → X) (f g : X → Y) : Prop :=
  f ∘ s = g ∘ s ∧ ∀ (T : Type u) (t : T → X), f ∘ t = g ∘ t → ∃! u : T → S, s ∘ u = t

variable {S X : Type u} {s : S → X}

/-- cat.cues.classifier.proof-equaliser, step 1. Each output is marked. -/
theorem fork (s : S → X) : row s ∘ s = allYes X ∘ s := by
  funext d
  exact (marked s (s d)).mpr ⟨d, rfl⟩

/-- cat.cues.classifier.proof-equaliser, step 2. Assemble the unique preimages. -/
theorem factor (hs : Injective s) {T : Type u} (f : T → X)
    (h : row s ∘ f = allYes X ∘ f) : ∃ u : T → S, s ∘ u = f := by
  have marks : ∀ r, row s (f r) = true := fun r => congrFun h r
  have preimage : ∀ r, ∃! d, s d = f r := by
    intro r
    obtain ⟨d, hd⟩ := (marked s (f r)).mp (marks r)
    exact ⟨d, hd, fun e he => hs (he.trans hd.symm)⟩
  choose u hu using fun r => (preimage r).exists
  exact ⟨u, funext hu⟩

/-- cat.cues.classifier.proof-equaliser, step 3. Cancel s pointwise. -/
theorem unique_factor (hs : Injective s) {T : Type u} {u w : T → S}
    (h : s ∘ w = s ∘ u) : w = u :=
  funext fun r => hs (congrFun h r)

/-- cat.cues.classifier.proof-equaliser, step 3. Combine the fork and unique factorisation. -/
theorem equaliser (hs : Injective s) : Equalises s (row s) (allYes X) := by
  refine ⟨fork s, ?_⟩
  intro T f h
  obtain ⟨u, hu⟩ := factor hs f h
  exact ⟨u, hu, fun w hw => unique_factor hs (hw.trans hu.symm)⟩

/-- cat.cues.classifier.proof-equaliser, step 4. The singleton leg is forced. -/
theorem bang_only {T : Type u} (b : T → Unit) : b = bang T :=
  funext fun _ => Subsingleton.elim _ _

/-- cat.cues.classifier.proof-equaliser, step 4. Reassociate the constant row. -/
theorem allYes_comp {T : Type u} (f : T → X) : allYes X ∘ f = yes ∘ bang T := by
  unfold allYes
  rw [Function.comp_assoc, bang_only (bang X ∘ f)]

/-- cat.cues.classifier.proof-equaliser, step 4. The same maps solve both lifting problems. -/
theorem reread (s : S → X) (χ : X → Bool) : Equalises s χ (allYes X) ↔ Pulls s yes χ := by
  constructor
  · rintro ⟨comm, lift⟩
    refine ⟨bang S, comm.trans (allYes_comp s), ?_⟩
    intro T f b h
    rw [bang_only b] at h ⊢
    obtain ⟨u, hu, only⟩ := lift T f (h.trans (allYes_comp f).symm)
    exact ⟨u, ⟨hu, bang_only (bang S ∘ u)⟩, fun w hw => only w hw.1⟩
  · rintro ⟨q, comm, lift⟩
    rw [bang_only q] at comm lift
    refine ⟨comm.trans (allYes_comp s).symm, ?_⟩
    intro T f h
    obtain ⟨u, hu, only⟩ := lift T f (bang T) (h.trans (allYes_comp f))
    exact ⟨u, hu.1, fun w hw => only w ⟨hw, bang_only (bang S ∘ w)⟩⟩

/-- cat.cues.classifier.proof-equaliser, step 5. Probe a yes with a singleton fork. -/
theorem force (s : S → X) (χ : X → Bool) (pb : Pulls s yes χ) : χ = row s := by
  obtain ⟨comm, lift⟩ := (reread s χ).mpr pb
  have hit : ∀ d, χ (s d) = true := fun d => congrFun comm d
  have back : ∀ x, χ x = true → x ∈ Set.range s := by
    intro x hx
    obtain ⟨u, hu, _⟩ := lift _ (fun _ : PUnit.{u+1} => x) (funext fun _ => hx)
    exact ⟨u PUnit.unit, congrFun hu PUnit.unit⟩
  apply sameBits
  intro x
  rw [marked]
  refine ⟨back x, ?_⟩
  rintro ⟨d, rfl⟩
  exact hit d

/-- cat.cues.classifier.proof-equaliser, steps 1–5. Existence and uniqueness of the row. -/
theorem classifier_by_equaliser {s : S → X} (hs : Injective s) :
    Pulls s yes (row s) ∧ ∀ χ : X → Bool, Pulls s yes χ → χ = row s :=
  ⟨(reread s (row s)).mp (equaliser hs), force s⟩

/-- cat.cues.classifier.proof-equaliser, empty-source paragraph after step 5. -/
theorem empty_source [IsEmpty S] (s : S → X) :
    (∀ x, row s x = false) ∧ ∀ (T : Type u) (f : T → X),
      row s ∘ f = allYes X ∘ f → IsEmpty T := by
  have no (x : X) : row s x = false := by
    cases h : row s x with
    | false => rfl
    | true =>
      obtain ⟨d, _⟩ := (marked s x).mp h
      exact isEmptyElim d
  refine ⟨no, ?_⟩
  intro T f h
  refine ⟨fun r => ?_⟩
  have yesAt : row s (f r) = true := congrFun h r
  exact Bool.false_ne_true ((no (f r)).symm.trans yesAt)

end Arche.Lessons.Category.CharacteristicEqualiser
