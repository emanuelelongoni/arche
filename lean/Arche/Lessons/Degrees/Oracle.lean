import Arche.Lessons.Degrees.Shared

/-! # Finite computations see finitely much (logic.degrees.oracle.proof) -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Oracle
open Shared

/-! ### Step 1: the use -/

/-- A finished computation has a finite number `k` of steps and a bound `u` for its questions. A
beginning of `χ_A` that is as long as both gives the same value. -/
lemma exists_start {A : Set ℕ} {e x y : ℕ} (h : y ∈ phi A e x) :
    ∃ n, phiFin e (start A n) x = some y := by
  obtain ⟨k, d, hd, rfl⟩ := Code.exists_evaln_eq_some_of_mem_eval
    (σ := fun z => some (chi A z).toNat) (fun z y hy => by
      rw [Set.oracle_apply, Part.mem_some_iff, indicator_eq] at hy; rw [hy]) h
  refine ⟨max k d.use, Option.map_eq_some_iff.2 ⟨d, ?_, rfl⟩⟩
  rw [length_start]
  refine Code.evaln_mono (le_max_left _ _) (Code.evaln_eq_some_of_eqOn hd fun z hz => ?_)
  simp [answers, start_getElem? (lt_of_lt_of_le hz (le_max_right k d.use))]

/-- Conversely the answers in `σ` are the ones of `A`. -/
lemma mem_phi_of_begins {A : Set ℕ} {e x y : ℕ} {σ : List Bool} (hσ : Begins σ A)
    (h : phiFin e σ x = some y) : y ∈ phi A e x := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
  refine Code.evaln_sound hd fun z _ y hy => ?_
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 hy
  rw [Set.oracle_apply, Part.mem_some_iff, indicator_eq, hσ z b hb]

/-- Part (a), first half. -/
theorem use {A : Set ℕ} {e x y : ℕ} :
    y ∈ phi A e x ↔ ∃ σ, Begins σ A ∧ phiFin e σ x = some y :=
  ⟨fun h => let ⟨n, hn⟩ := exists_start h; ⟨_, begins_start A n, hn⟩,
    fun ⟨_, hσ, h⟩ => mem_phi_of_begins hσ h⟩

/-- `φ_e^A(x)` is defined if and only if some beginning of `χ_A` gives a value. -/
lemma dom_phi_iff {A : Set ℕ} {e x : ℕ} :
    (phi A e x).Dom ↔ ∃ n, (phiFin e (start A n) x).isSome := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := exists_start (Part.get_mem h)
    exact ⟨n, by rw [hn]; rfl⟩
  · rintro ⟨n, hn⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
    exact Part.dom_iff_mem.2 ⟨y, mem_phi_of_begins (begins_start A n) hy⟩

/-- Part (a), second half: run the program for `|σ|` steps. -/
theorem decidable_run :
    ComputablePred fun p : ℕ × List Bool × ℕ × ℕ => phiFin p.1 p.2.1 p.2.2.1 = some p.2.2.2 := by
  have h : Primrec fun p : ℕ × List Bool × ℕ × ℕ => phiFin p.1 p.2.1 p.2.2.1 :=
    primrec_phiFin.comp (Primrec.fst.pair ((Primrec.fst.comp .snd).pair
      (Primrec.fst.comp (Primrec.snd.comp .snd))))
  have h' : Primrec fun p : ℕ × List Bool × ℕ × ℕ => some p.2.2.2 :=
    Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp .snd))
  exact (PrimrecRel.comp Primrec.eq h h').computablePred

/-! ### Step 2: the order -/

/-- The program `c` in which each question is answered by running the program `d`. -/
def subst (d : Code) : Code → Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => d
  | .pair a b => .pair (subst d a) (subst d b)
  | .comp a b => .comp (subst d a) (subst d b)
  | .prec a b => .prec (subst d a) (subst d b)
  | .rfind' a => .rfind' (subst d a)

lemma eval_subst (O : ℕ →. ℕ) (d c : Code) :
    Code.eval O (subst d c) = Code.eval (Code.eval O d) c := by
  induction c with
  | zero | succ | left | right => funext n; simp [subst]
  | oracle => simp [subst]
  | pair a b iha ihb => funext n; simp [subst, iha, ihb]
  | comp a b iha ihb => funext n; simp [subst, iha, ihb]
  | prec a b iha ihb =>
    funext n
    obtain ⟨m, k, rfl⟩ : ∃ m k, n = Nat.pair m k := ⟨_, _, (Nat.pair_unpair n).symm⟩
    induction k with
    | zero => simp only [subst, Code.eval_prec_zero, iha]
    | succ k ih =>
      simp only [subst] at ih
      simp only [subst, Code.eval_prec_succ, ihb, ih]
  | rfind' a iha =>
    funext n
    obtain ⟨m, k, rfl⟩ : ∃ m k, n = Nat.pair m k := ⟨_, _, (Nat.pair_unpair n).symm⟩
    simp only [subst, Code.eval_rfind', iha]

/-- If `B ≤_T A`, each program with the oracle `B` can be replaced by one with the oracle `A`. -/
lemma exists_phi_of_red {A B : Set ℕ} (h : B ≤ₜ A) (e : ℕ) : ∃ i, phi A i = phi B e := by
  obtain ⟨j, hj⟩ := h
  exact ⟨encode (subst (ofNat Code j) (ofNat Code e)), by
    rw [phi, ofNat_encode, eval_subst]; exact congrArg (Code.eval · _) hj⟩

theorem red_refl (A : Set ℕ) : A ≤ₜ A := ⟨encode Code.oracle, by simp [phi]⟩

theorem red_trans {A B C : Set ℕ} (hC : C ≤ₜ B) (hB : B ≤ₜ A) : C ≤ₜ A := by
  obtain ⟨e, he⟩ := hC
  obtain ⟨i, hi⟩ := exists_phi_of_red hB e
  exact ⟨i, hi.trans he⟩

lemma oracle_injective : Function.Injective Set.oracle := fun A B h => by
  ext x
  have := congrFun h x
  rw [Set.oracle_apply, Set.oracle_apply, Part.some_inj, indicator_eq, indicator_eq] at this
  rw [← chi_iff, ← chi_iff]
  cases hA : chi A x <;> cases hB : chi B x <;> simp_all

/-- There are only countably many programs. -/
theorem countable_red (A : Set ℕ) : {B | B ≤ₜ A}.Countable :=
  ((Set.countable_range (phi A)).preimage oracle_injective).mono fun _ h => h

/-! ### Step 3: two lists -/

lemma listable_of_red_listable {A B C : Set ℕ} (hC : Listable C B) (hB : B ≤ₜ A) :
    Listable C A := by
  obtain ⟨e, he⟩ := hC
  obtain ⟨i, hi⟩ := exists_phi_of_red hB e
  exact ⟨i, fun x => by rw [he, hi]⟩

/-- A program that stops exactly if the value of `χ_B` is `b`. -/
lemma listable_value {A B : Set ℕ} (h : B ≤ₜ A) (b : Bool) : Listable {x | chi B x = b} A := by
  have hp : Primrec fun c : Bool => if c = b then some () else none :=
    Primrec.ite (Primrec.eq.comp .id (.const b)) (.const _) (.const _)
  obtain ⟨e, he⟩ := listable_search (A := A) (f := fun x _ => if chi B x = b then some () else none)
    (hp.computableIn.comp ((red_iff_computableIn.1 h).comp .fst))
  refine ⟨e, fun x => ?_⟩
  rw [← he]
  by_cases hx : chi B x = b <;> simp [hx]

/-- Run the programs for `B` and for its complement for `k = 0, 1, 2, …` steps until one stops. -/
lemma red_of_listable {A B : Set ℕ} (h : Listable B A) (h' : Listable Bᶜ A) : B ≤ₜ A := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨j, hj⟩ := h'
  let P (x k : ℕ) : Prop :=
    ((phiFin i (start A k) x).isSome || (phiFin j (start A k) x).isSome) = true
  have hex (x : ℕ) : ∃ k, P x k := by
    by_cases hx : x ∈ B
    · obtain ⟨k, hk⟩ := dom_phi_iff.1 ((hi x).1 hx)
      exact ⟨k, by simp [P, hk]⟩
    · obtain ⟨k, hk⟩ := dom_phi_iff.1 ((hj x).1 hx)
      exact ⟨k, by simp [P, hk]⟩
  have hs (e : ℕ) : ComputableIn₂ {A.oracle} fun x k => (phiFin e (start A k) x).isSome :=
    Primrec.option_isSome.computableIn.comp (computableIn_phiFin_start A (.const e) .id)
  have hP : ComputableIn₂ {A.oracle} fun x k => decide (P x k) :=
    RecursiveIn.of_eq (Primrec.or.computableIn.comp ((hs i).pair (hs j))) fun p => by simp [P]
  have hfind := ComputableIn.find hP hex
  refine red_iff_computableIn.2 (RecursiveIn.of_eq ((hs i).comp (ComputableIn.id.pair hfind)) ?_)
  intro x
  refine congrArg Part.some (Bool.eq_iff_iff.2 ⟨fun hx => ?_, fun hx => ?_⟩)
  · exact chi_iff.2 ((hi x).2 (dom_phi_iff.2 ⟨_, hx⟩))
  · have := Nat.find_spec (hex x)
    rcases (Bool.or_eq_true _ _).mp this with h | h
    · exact h
    · exact absurd (chi_iff.1 hx) ((hj x).2 (dom_phi_iff.2 ⟨_, h⟩))

theorem red_iff_listable {A B : Set ℕ} : B ≤ₜ A ↔ Listable B A ∧ Listable Bᶜ A := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => red_of_listable h.1 h.2⟩
  · convert listable_value h true using 1
    ext x; simp [chi]
  · convert listable_value h false using 1
    ext x; simp [chi]

/-- logic.degrees.oracle.proof. (a) `φ_e^A(x) = y` if and only if `φ_e^σ(x) = y` for some beginning
`σ` of `χ_A`, and the relation `φ_e^σ(x) = y` is decidable. (b) `≤_T` is reflexive and transitive, and
only countably many sets are computable from `A`. (c) `B ≤_T A` if and only if `B` and its complement
are listable in `A`. -/
theorem oracle :
    ((∀ (A : Set ℕ) (e x y : ℕ), y ∈ phi A e x ↔ ∃ σ, Begins σ A ∧ phiFin e σ x = some y) ∧
      ComputablePred fun p : ℕ × List Bool × ℕ × ℕ => phiFin p.1 p.2.1 p.2.2.1 = some p.2.2.2) ∧
    ((∀ A : Set ℕ, A ≤ₜ A) ∧ (∀ A B C : Set ℕ, C ≤ₜ B → B ≤ₜ A → C ≤ₜ A) ∧
      ∀ A : Set ℕ, {B | B ≤ₜ A}.Countable) ∧
    ∀ A B : Set ℕ, B ≤ₜ A ↔ Listable B A ∧ Listable Bᶜ A :=
  ⟨⟨fun _ _ _ _ => use, decidable_run⟩,
    ⟨red_refl, fun _ _ _ => red_trans, countable_red⟩, fun _ _ => red_iff_listable⟩

end Arche.Lessons.Degrees.Oracle
