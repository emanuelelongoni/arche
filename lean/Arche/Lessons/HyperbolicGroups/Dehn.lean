import Arche.Lessons.HyperbolicGroups.Words
import Mathlib.GroupTheory.PresentedGroup

/-! `grp.hyperbolic.dehn`: Dehn's algorithm in a hyperbolic group. -/

namespace Arche.Lessons.HyperbolicGroups.Dehn

open Arche.Lessons.HyperbolicGroups Words

/-- Words in the letters `s` and `s⁻¹`. -/
abbrev Word (I : Type*) := List (I × Bool)

section Program

variable {A : Type*} [DecidableEq A]

/-- A rule `(u, v)` with `v` shorter than `u`. -/
structure Rule (A : Type*) where
  u : List A
  v : List A
  shorter : v.length < u.length

/-- Replace the first occurrence of `u` in a word by `v`, if there is one. -/
def replace (u v : List A) : List A → Option (List A)
  | [] => if u = [] then some v else none
  | a :: w => if u <+: a :: w then some (v ++ (a :: w).drop u.length)
      else (replace u v w).map (a :: ·)

lemma replace_some {u v : List A} : ∀ {w w' : List A}, replace u v w = some w' →
    ∃ a b, w = a ++ u ++ b ∧ w' = a ++ v ++ b := by
  intro w
  induction w with
  | nil =>
    intro w' h
    unfold replace at h
    split at h
    · next e => exact ⟨[], [], by simp [e], by simpa using h.symm⟩
    · simp at h
  | cons x w ih =>
    intro w' h
    unfold replace at h
    split at h
    · next e =>
      obtain ⟨b, hb⟩ := e
      refine ⟨[], b, by simpa using hb.symm, ?_⟩
      rw [← hb] at h
      simpa using h.symm
    · obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨a, b, rfl, rfl⟩ := ih hz
      exact ⟨x :: a, b, by simp, by simp⟩

lemma replace_none {u v : List A} : ∀ {w : List A}, replace u v w = none →
    ∀ a b, w ≠ a ++ u ++ b := by
  intro w
  induction w with
  | nil =>
    intro h a b e
    have : u = [] := by simp_all
    simp [replace, this] at h
  | cons x w ih =>
    intro h a b e
    unfold replace at h
    split at h
    · simp at h
    · next no =>
      cases a with
      | nil => exact no ⟨b, by simpa using e.symm⟩
      | cons y a =>
        simp only [List.cons_append, List.cons.injEq] at e
        exact ih (Option.map_eq_none_iff.mp h) a b e.2

/-- One step of the program: the first rule of the list that applies. -/
def step (rules : List (Rule A)) (w : List A) : Option (List A) :=
  rules.findSome? fun r => replace r.u r.v w

lemma step_some {rules : List (Rule A)} {w w' : List A} (h : step rules w = some w') :
    ∃ r ∈ rules, ∃ a b, w = a ++ r.u ++ b ∧ w' = a ++ r.v ++ b := by
  obtain ⟨r, hr, e⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨r, hr, replace_some e⟩

lemma step_shorter {rules : List (Rule A)} {w w' : List A} (h : step rules w = some w') :
    w'.length < w.length := by
  obtain ⟨r, _, a, b, rfl, rfl⟩ := step_some h
  have := r.shorter
  simp
  omega

/-- The program: replace as long as a rule applies. The second component counts the
replacements. -/
def run (rules : List (Rule A)) (w : List A) : List A × ℕ :=
  match h : step rules w with
  | none => (w, 0)
  | some w' => ((run rules w').1, (run rules w').2 + 1)
termination_by w.length
decreasing_by exact step_shorter h

/-- The answer of the program: is the last word empty? -/
def answer (rules : List (Rule A)) (w : List A) : Bool := (run rules w).1.isEmpty

/-- Each replacement makes the word shorter, no rule applies at the end, and what each
replacement keeps is kept. -/
lemma run_spec {rules : List (Rule A)} {B : Type*} (value : List A → B)
    (keep : ∀ r ∈ rules, ∀ a b, value (a ++ r.v ++ b) = value (a ++ r.u ++ b)) (n : ℕ) :
    ∀ w : List A, w.length = n → (run rules w).2 + (run rules w).1.length ≤ w.length ∧
      step rules (run rules w).1 = none ∧ value (run rules w).1 = value w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    rw [run]
    split
    · next h => exact ⟨by simp, h, rfl⟩
    · next w' h =>
      have lt := step_shorter h
      obtain ⟨a, b, c⟩ := ih _ (hw ▸ lt) w' rfl
      refine ⟨by simp only; omega, b, c.trans ?_⟩
      obtain ⟨r, hr, x, y, rfl, rfl⟩ := step_some h
      exact keep r hr x y

end Program

variable {G I : Type*} [Group G] (S : Group.Generators G I)

/-- `K = 2⌊2δ⌋ + 2`. -/
noncomputable def bound (δ : ℝ) : ℕ := 2 * ⌊2 * δ⌋₊ + 2

/-- Step 1: a nonempty word with the value `e` has a short subword that is not shortest. -/
theorem shortcut {δ : ℝ} (hyp : Hyp (WordSpace S) δ) {w : Word I} (ne : w ≠ [])
    (one : S.wordProd w = 1) : ∃ a u b v : Word I, w = a ++ u ++ b ∧ u.length ≤ bound δ ∧
      v.length < u.length ∧ S.wordProd v = S.wordProd u := by
  by_contra bad
  -- Otherwise each subword of length `l ≤ K` has a value of length `l`.
  have geo (a u b : Word I) (e : w = a ++ u ++ b) (hu : u.length ≤ bound δ) :
      S.wordLength (S.wordProd u) = u.length := by
    refine le_antisymm (S.wordLength_wordProd_le u) ?_
    by_contra lt
    obtain ⟨v, hv, ev⟩ := S.exists_isGeodesic (S.wordProd u)
    exact bad ⟨a, u, b, v, e, hu, by rw [← hv.eq, ev]; omega, ev⟩
  have long : bound δ < w.length := by
    by_contra h
    have := geo [] w [] (by simp) (by omega)
    rw [one, S.wordLength_one] at this
    exact ne (List.length_eq_zero_iff.mp this.symm)
  let p (i : ℕ) : G := S.wordProd (w.take i)
  have p0 : p 0 = 1 := by simp [p]
  have pn : p w.length = 1 := by simp [p, one]
  have d (i l : ℕ) (h : i + l ≤ w.length) (hl : l ≤ bound δ) :
      S.wordLength ((p i)⁻¹ * p (i + l)) = l := by
    have len : ((w.drop i).take l).length = l := by simp; omega
    have cut : w = w.take i ++ (w.drop i).take l ++ (w.drop i).drop l := by
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    have := geo _ _ _ cut (by omega)
    rw [len] at this
    have e : p (i + l) = p i * S.wordProd ((w.drop i).take l) := by
      simp only [p, List.take_add, S.wordProd_append]
    rw [e, inv_mul_cancel_left, this]
  -- The farthest point `p m`.
  obtain ⟨m, hm, far⟩ := Finset.exists_max_image (Finset.range (w.length + 1))
    (fun i => S.wordLength (p i)) ⟨0, by simp⟩
  simp only [Finset.mem_range] at hm far
  set k := ⌊2 * δ⌋₊ + 1 with hk
  have K : bound δ = 2 * k := by simp only [bound]; omega
  have low : k ≤ m := by
    by_contra h
    have a := d 0 m (by omega) (by omega)
    have b := d 0 (m + 1) (by omega) (by omega)
    have c := far (m + 1) (by omega)
    simp only [p0, inv_one, one_mul, zero_add] at a b
    omega
  have up : m + k ≤ w.length := by
    by_contra h
    have a := d m (w.length - m) (by omega) (by omega)
    have b := d (m - 1) (w.length - m + 1) (by omega) (by omega)
    have c := far (m - 1) (by omega)
    rw [show m + (w.length - m) = w.length by omega, pn, mul_one, S.wordLength_inv] at a
    rw [show m - 1 + (w.length - m + 1) = w.length by omega, pn, mul_one, S.wordLength_inv] at b
    omega
  have ab := d (m - k) (2 * k) (by omega) (by omega)
  have am := d (m - k) k (by omega) (by omega)
  have mb := d m k up (by omega)
  rw [show m - k + 2 * k = m + k by omega] at ab
  rw [Nat.sub_add_cancel low] at am
  have ineq := four S hyp (p (m - k)) (p (m + k)) (p m) 1
  rw [ab, am, Words.flip S (p (m + k)) (p m), mb] at ineq
  simp only [mul_one, S.wordLength_inv] at ineq
  have a : (S.wordLength (p (m - k)) : ℝ) ≤ S.wordLength (p m) :=
    Nat.cast_le.mpr (far _ (by omega))
  have b : (S.wordLength (p (m + k)) : ℝ) ≤ S.wordLength (p m) :=
    Nat.cast_le.mpr (far _ (by omega))
  have c : max ((k : ℝ) + S.wordLength (p (m + k))) ((k : ℝ) + S.wordLength (p (m - k))) ≤
      k + S.wordLength (p m) := max_le (by linarith) (by linarith)
  have f : 2 * δ < k := by rw [hk]; push_cast; exact Nat.lt_floor_add_one _
  push_cast at ineq
  linarith

/-- The words `uv⁻¹` with `|u| ≤ K`, `v` shorter and the same value. -/
def relators (δ : ℝ) : Set (Word I) :=
  {r | ∃ u v : Word I, u.length ≤ bound δ ∧ v.length < u.length ∧
    S.wordProd u = S.wordProd v ∧ r = u ++ FreeGroup.invRev v}

lemma relators_finite [Finite I] (δ : ℝ) : (relators S δ).Finite := by
  have fin := List.finite_length_le (I × Bool) (bound δ)
  refine ((fin.prod fin).image fun q => q.1 ++ FreeGroup.invRev q.2).subset ?_
  rintro _ ⟨u, v, hu, hv, _, rfl⟩
  exact Set.mem_image_of_mem (fun q : Word I × Word I => q.1 ++ FreeGroup.invRev q.2)
    (Set.mk_mem_prod (show u.length ≤ _ from hu) (show v.length ≤ _ from hv.le.trans hu))

lemma relator_value {δ : ℝ} {r : Word I} (h : r ∈ relators S δ) : S.wordProd r = 1 := by
  obtain ⟨u, v, _, _, e, rfl⟩ := h
  rw [S.wordProd_append, S.wordProd_invRev, e, mul_inv_cancel]

/-- Step 2, by induction on the length. -/
theorem conjugates {δ : ℝ} (hyp : Hyp (WordSpace S) δ) (n : ℕ) : ∀ w : Word I, w.length = n →
    S.wordProd w = 1 → ∃ L : List (FreeGroup I), L.length ≤ n ∧
      (∀ x ∈ L, ∃ c : FreeGroup I, ∃ r ∈ relators S δ, x = c * FreeGroup.mk r * c⁻¹) ∧
      L.prod = FreeGroup.mk w := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw one
    by_cases ne : w = []
    · exact ⟨[], by simp, by simp, by simp [ne, FreeGroup.one_eq_mk]⟩
    obtain ⟨a, u, b, v, rfl, hu, hv, e⟩ := shortcut S hyp ne one
    simp only [List.length_append] at hw
    obtain ⟨L, hL, conj, prod⟩ := ih (a ++ v ++ b).length (by simp; omega) (a ++ v ++ b) rfl
      (by rw [← one]; simp only [S.wordProd_append, e])
    refine ⟨FreeGroup.mk a * FreeGroup.mk (u ++ FreeGroup.invRev v) * (FreeGroup.mk a)⁻¹ :: L,
      ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons] at hL ⊢
      omega
    · rintro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨_, _, ⟨u, v, hu, hv, e.symm, rfl⟩, rfl⟩
      · exact conj x hx
    · rw [List.prod_cons, prod]
      simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk]
      group

/-- Step 2: the kernel is generated by the conjugates of the relators. -/
theorem kernel {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    Subgroup.normalClosure (FreeGroup.mk '' relators S δ) = S.lift.ker := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro _ ⟨r, hr, rfl⟩
    exact relator_value S hr
  · intro x hx
    obtain ⟨w, rfl⟩ := Quot.exists_rep x
    obtain ⟨L, _, conj, prod⟩ := conjugates S hyp _ w rfl hx
    change FreeGroup.mk w ∈ _
    rw [← prod]
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨c, r, hr, rfl⟩ := conj x hx
    exact Subgroup.normalClosure_normal.conj_mem _
      (Subgroup.subset_normalClosure (Set.mem_image_of_mem _ hr)) c

/-- Step 2: the presentation. -/
theorem presentation {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    ∃ f : PresentedGroup (FreeGroup.mk '' relators S δ) ≃* G,
      ∀ i, f (PresentedGroup.of i) = S.val i := by
  refine ⟨(QuotientGroup.quotientMulEquivOfEq (kernel S hyp)).trans
    (QuotientGroup.quotientKerEquivOfSurjective S.lift S.lift_surjective), fun i => ?_⟩
  change S.lift (FreeGroup.of i) = S.val i
  simp

/-- The list of rules of the program: all pairs `(u, v)` with `|u| ≤ K`, `v` shorter, and the
same value. -/
def Complete (δ : ℝ) (rules : List (Rule (I × Bool))) : Prop :=
  ∀ r, r ∈ rules ↔ r.u.length ≤ bound δ ∧ S.wordProd r.u = S.wordProd r.v

lemma rules_exist [Finite I] (δ : ℝ) : ∃ rules, Complete S δ rules := by
  classical
  have fin := List.finite_length_le (I × Bool) (bound δ)
  have f2 : {r : Rule (I × Bool) | r.u.length ≤ bound δ ∧
      S.wordProd r.u = S.wordProd r.v}.Finite := by
    let f : Rule (I × Bool) → Word I × Word I := fun r => (r.u, r.v)
    have im : (f '' {r | r.u.length ≤ bound δ ∧ S.wordProd r.u = S.wordProd r.v}).Finite := by
      apply (fin.prod fin).subset
      rintro _ ⟨r, hr, rfl⟩
      exact Set.mk_mem_prod (show r.u.length ≤ _ from hr.1)
        (show r.v.length ≤ _ from r.shorter.le.trans hr.1)
    refine im.of_finite_image ?_
    rintro ⟨u, v, _⟩ _ ⟨u', v', _⟩ _ h
    simpa [f] using h
  exact ⟨f2.toFinset.toList, fun r => by simp⟩

/-- Step 3: the program is correct and makes at most `n` replacements. -/
theorem program [DecidableEq I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ)
    {rules : List (Rule (I × Bool))} (all : Complete S δ rules) (w : Word I) :
    (answer rules w = true ↔ S.wordProd w = 1) ∧ (run rules w).2 ≤ w.length := by
  obtain ⟨len, stop, value⟩ := run_spec (rules := rules) S.wordProd (fun r hr a b => by
    simp only [S.wordProd_append, ((all r).mp hr).2]) _ w rfl
  refine ⟨?_, by omega⟩
  rw [answer, List.isEmpty_iff]
  constructor
  · intro h
    rw [← value, h, S.wordProd_nil]
  · intro h
    by_contra ne
    obtain ⟨a, u, b, v, e, hu, hv, uv⟩ := shortcut S hyp ne (value.trans h)
    have mem : (⟨u, v, hv⟩ : Rule (I × Bool)) ∈ rules := (all _).mpr ⟨hu, uv.symm⟩
    exact replace_none (List.findSome?_eq_none_iff.mp stop _ mem) a b e

/-- grp.hyperbolic.dehn.proof -/
theorem dehn [Finite I] [DecidableEq I] {δ : ℝ} (hyp : Hyp (WordSpace S) δ) :
    (∀ w : Word I, w ≠ [] → S.wordProd w = 1 → ∃ a u b v : Word I, w = a ++ u ++ b ∧
      u.length ≤ 2 * ⌊2 * δ⌋₊ + 2 ∧ v.length < u.length ∧ S.wordProd v = S.wordProd u) ∧
    (relators S δ).Finite ∧
    Subgroup.normalClosure (FreeGroup.mk '' relators S δ) = S.lift.ker ∧
    (∃ f : PresentedGroup (FreeGroup.mk '' relators S δ) ≃* G,
      ∀ i, f (PresentedGroup.of i) = S.val i) ∧
    (∀ w : Word I, S.wordProd w = 1 → ∃ L : List (FreeGroup I), L.length ≤ w.length ∧
      (∀ x ∈ L, ∃ c : FreeGroup I, ∃ r ∈ relators S δ, x = c * FreeGroup.mk r * c⁻¹) ∧
      L.prod = FreeGroup.mk w) ∧
    (∃ rules, Complete S δ rules) ∧
    ∀ rules, Complete S δ rules → ∀ w : Word I,
      (answer rules w = true ↔ S.wordProd w = 1) ∧ (run rules w).2 ≤ w.length :=
  ⟨fun _ ne one => shortcut S hyp ne one, relators_finite S δ, kernel S hyp,
    presentation S hyp, fun w => conjugates S hyp _ w rfl, rules_exist S δ,
    fun _ all w => program S hyp all w⟩

end Arche.Lessons.HyperbolicGroups.Dehn

