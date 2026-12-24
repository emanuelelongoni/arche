import Mathlib
open Ordinal Order
open scoped Ordinal Cardinal
noncomputable section
namespace Arche.Lessons.OrdinalSets.NormalForm
universe u
abbrev Form := List (Ordinal.{u} × ℕ)

def value : Form → Ordinal
  | [] => 0
  | (e,c)::t => ω ^ e * c + value t

def valid : Form → Prop
  | [] => True
  | (e,c)::t => 0 < c ∧ (∀ p ∈ t, p.1 < e) ∧ valid t

def before : Form → Form → Prop
  | [], t => t ≠ []
  | _::_, [] => False
  | (e,c)::s, (d,k)::t =>
      e < d ∨ (e = d ∧ (c < k ∨ (c = k ∧ before s t)))

lemma small {s : Form} (hs : valid s) {d : Ordinal}
    (hd : ∀ p ∈ s, p.1 < d) : value s < ω ^ d := by
  induction s generalizing d with
  | nil => exact opow_pos _ omega0_pos
  | cons p t ih =>
    obtain ⟨e,c⟩ := p
    obtain ⟨_,he,ht⟩ := hs
    exact opow_mul_add_lt_opow (natCast_lt_omega0 c) (ih ht he) (hd _ List.mem_cons_self)

lemma head_le {e : Ordinal} {c : ℕ} {t : Form} (hc : 0 < c) :
    ω ^ e ≤ value ((e,c)::t) := by
  change _ ≤ ω ^ e * c + value t
  apply le_trans _ le_self_add
  simpa using mul_le_mul_right (show (1 : Ordinal) ≤ (c : Ordinal) by exact_mod_cast hc) (ω ^ e)

lemma leading {a : Ordinal} (ha : 0 < a) :
    ∃ e : Ordinal, ω ^ e ≤ a ∧ a < ω ^ e * ω := by
  let S : Set Ordinal := {g | a < ω ^ g}
  have ne : S.Nonempty := ⟨succ a, (lt_succ a).trans_le (right_le_opow _ one_lt_omega0)⟩
  have h := wellFounded_lt.min_mem S ne
  have m : ∀ d ∈ S, ¬ d < wellFounded_lt.min S ne :=
    fun d hd => wellFounded_lt.not_lt_min S hd
  generalize wellFounded_lt.min S ne = g at h m
  change a < ω ^ g at h
  induction g using Ordinal.limitRecOn with
  | zero => rw [opow_zero] at h; exact (h.not_ge (one_le_iff_pos.mpr ha)).elim
  | add_one e _ =>
    rw [opow_add_one] at h
    exact ⟨e, le_of_not_gt (fun he => m e he (lt_succ e)), h⟩
  | limit g hg _ =>
    obtain ⟨d,hd,had⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hg).mp h
    exact (m d had hd).elim

lemma existsForm (a : Ordinal) : ∃ t : Form, valid t ∧ value t = a := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rcases eq_or_ne a 0 with rfl|ha
    · exact ⟨[], trivial, rfl⟩
    obtain ⟨e,lo,hi⟩ := leading (pos_of_ne_zero ha)
    have nz := (opow_pos e omega0_pos).ne'
    obtain ⟨c,hc⟩ := lt_omega0.mp ((lt_mul_iff_div_lt nz).mp hi)
    have cp := (Ordinal.div_pos nz).mpr lo
    rw [hc] at cp
    have rem := Ordinal.mod_lt a nz
    obtain ⟨t,ht,eq⟩ := ih _ (rem.trans_le lo)
    refine ⟨(e,c)::t, ⟨by exact_mod_cast cp, ?_, ht⟩, ?_⟩
    · rw [← eq] at rem
      cases t with
      | nil => simp
      | cons p s =>
        obtain ⟨d,k⟩ := p
        obtain ⟨hk,hd,_⟩ := ht
        have de := (opow_lt_opow_iff_right one_lt_omega0).mp
          ((head_le hk).trans_lt rem)
        intro p hp
        rcases List.mem_cons.mp hp with rfl|hp
        · exact de
        · exact (hd p hp).trans de
    · simp only [value, eq, ← hc, Ordinal.div_add_mod]

lemma compareForms {s t : Form} (hs : valid s) (ht : valid t) :
    (before s t → value s < value t) ∧ (s = t ∨ before s t ∨ before t s) := by
  induction s generalizing t with
  | nil =>
    cases t with
    | nil => simp [before]
    | cons p t =>
      obtain ⟨e,c⟩ := p
      exact ⟨fun _ => (opow_pos _ omega0_pos).trans_le (head_le ht.1),
        Or.inr (Or.inl (List.cons_ne_nil _ _))⟩
  | cons p s ih =>
    obtain ⟨e,c⟩ := p
    cases t with
    | nil => exact ⟨False.elim, Or.inr (Or.inr (List.cons_ne_nil _ _))⟩
    | cons p t =>
      obtain ⟨d,k⟩ := p
      obtain ⟨hc,he,hv⟩ := hs
      obtain ⟨hk,hd,hw⟩ := ht
      obtain ⟨lt,tri⟩ := ih hv hw
      constructor
      · intro h
        rcases h with ed|⟨rfl,ck|⟨rfl,h⟩⟩
        · exact (opow_mul_add_lt_opow (natCast_lt_omega0 c) (small hv he) ed).trans_le
            (head_le hk)
        · exact (opow_mul_add_lt_opow_mul (small hv he)
            (show (c : Ordinal) < k by exact_mod_cast ck)).trans_le le_self_add
        · exact (add_lt_add_iff_left _).mpr (lt h)
      · simp only [before, List.cons.injEq, Prod.mk.injEq]
        rcases lt_trichotomy e d with h|rfl|h <;> try tauto
        rcases lt_trichotomy c k with h|rfl|h <;> tauto

/-- logic.sets.normal-form.proof. Existence, uniqueness and first difference comparison. -/
theorem normalForm (a : Ordinal.{u}) (ha : 0 < a) :
    (∃! t : Form, t ≠ [] ∧ valid t ∧ value t = a) ∧
    ∀ s t : Form.{u}, valid s → valid t → (value s < value t ↔ before s t) := by
  obtain ⟨t,ht,eq⟩ := existsForm a
  constructor
  · refine ⟨t, ⟨?_,ht,eq⟩, ?_⟩
    · rintro rfl
      exact ha.ne eq
    · rintro s ⟨_,hs,es⟩
      rcases (compareForms hs ht).2 with h|h|h
      · exact h
      · exact ((compareForms hs ht).1 h).ne.elim (es.trans eq.symm)
      · exact ((compareForms ht hs).1 h).ne.elim (eq.trans es.symm)
  · intro s r hs hr
    refine ⟨fun h => ?_, (compareForms hs hr).1⟩
    rcases (compareForms hs hr).2 with rfl|b|b
    · exact (lt_irrefl _ h).elim
    · exact b
    · exact (h.asymm ((compareForms hr hs).1 b)).elim

