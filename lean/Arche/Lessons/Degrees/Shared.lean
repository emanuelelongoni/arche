import Mathlib.Tactic
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-! # Programs with an oracle

The programs are the codes `TauCeti.Oracle.Single.Code`: Mathlib's `Nat.Partrec.Code` with one more
instruction, `oracle`, which asks the oracle about its input. They are numbered by a bijection with `ℕ`.
`Code.eval O c` is the partial function that `c` computes with the oracle `O`, and
`Code.evaln σ k c x` is the run of `c` on `x` for `k` steps with the answers `σ`, which may be missing.
A successful run returns its output and its use, a bound for all questions. This file fixes the words of
logic.degrees.oracle for this model. -/

noncomputable section
open TauCeti.Oracle.Single Encodable Denumerable
open scoped Classical
namespace Arche.Lessons.Degrees.Shared

/-- `φ_e^A`, the partial function that the `e`-th program computes with the oracle `A`. -/
def phi (A : Set ℕ) (e : ℕ) : ℕ →. ℕ := Code.eval A.oracle (ofNat Code e)

/-- The answers of a finite sequence of zeros and ones: none at the places from `|σ|` on. -/
def answers (σ : List Bool) (z : ℕ) : Option ℕ := (σ[z]?).map Bool.toNat

/-- `φ_e^σ(x)`: the program runs for `|σ|` steps with the answers of `σ` and fails if it is not finished
or asks about a number that is not less than `|σ|`. -/
def phiFin (e : ℕ) (σ : List Bool) (x : ℕ) : Option ℕ :=
  (Code.evaln (answers σ) σ.length (ofNat Code e) x).map Code.Halt.output

/-- `χ_A` as a function to the two truth values. -/
def chi (A : Set ℕ) (z : ℕ) : Bool := decide (z ∈ A)

/-- `σ` is a beginning of `χ_A`. -/
def Begins (σ : List Bool) (A : Set ℕ) : Prop := ∀ z b, σ[z]? = some b → b = chi A z

/-- `χ_A(0), …, χ_A(n-1)`. -/
def start (A : Set ℕ) (n : ℕ) : List Bool := (List.range n).map (chi A)

/-- `B ≤_T A`: the characteristic function of `B`, which is `1` on `B` and `0` elsewhere, is some
`φ_e^A`. -/
def Red (B A : Set ℕ) : Prop := ∃ e, phi A e = B.oracle

@[inherit_doc] scoped infix:50 " ≤ₜ " => Red

/-- `B` is listable in `A`: it is the domain of some `φ_e^A`. -/
def Listable (B A : Set ℕ) : Prop := ∃ e, ∀ x, x ∈ B ↔ (phi A e x).Dom

/-- The jump `A' = {e : φ_e^A(e) is defined}`. -/
def jump (A : Set ℕ) : Set ℕ := {e | (phi A e e).Dom}

/-! ### The programs give Mathlib's relative computability -/

lemma recursiveIn_phi (A : Set ℕ) (e : ℕ) : Nat.RecursiveIn {A.oracle} (phi A e) :=
  Code.recursiveIn_eval _ _

lemma exists_phi {A : Set ℕ} {f : ℕ →. ℕ} (hf : Nat.RecursiveIn {A.oracle} f) : ∃ e, phi A e = f := by
  obtain ⟨c, hc⟩ := Code.exists_code.1 hf
  exact ⟨encode c, by simp [phi, hc]⟩

/-- `B ≤_T A` in the sense of the programs is `≤ᵀ` of Mathlib. -/
lemma red_iff_turingReducible {A B : Set ℕ} : B ≤ₜ A ↔ TuringReducible B.oracle A.oracle :=
  ⟨fun ⟨e, he⟩ => RecursiveIn.iff_nat.2 (he ▸ recursiveIn_phi A e),
    fun h => exists_phi (RecursiveIn.iff_nat.1 h)⟩

lemma indicator_eq (A : Set ℕ) (z : ℕ) : A.indicator 1 z = (chi A z).toNat := by
  by_cases h : z ∈ A <;> simp [chi, h]

lemma chi_iff {A : Set ℕ} {z : ℕ} : chi A z = true ↔ z ∈ A := by simp [chi]

/-- `B ≤_T A` says that the truth value of `x ∈ B` is computable with the oracle `A`. -/
lemma red_iff_computableIn {A B : Set ℕ} : B ≤ₜ A ↔ ComputableIn {A.oracle} (chi B) := by
  rw [red_iff_turingReducible, Set.turingReducible_iff_computableIn_indicator]
  have h1 : Primrec Bool.toNat := (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
    fun b => by cases b <;> rfl
  have h2 : Primrec fun n : ℕ => decide (n = 1) := Primrec.eq.decide.comp Primrec.id (Primrec.const 1)
  constructor <;> intro h
  · refine RecursiveIn.of_eq (h2.computableIn.comp h) fun x => ?_
    beta_reduce; rw [indicator_eq]; cases chi B x <;> simp
  · refine RecursiveIn.of_eq (h1.computableIn.comp h) fun x => ?_
    rw [indicator_eq]

/-- `B ≤_T ∅` says that `B` is decidable. -/
lemma red_empty_iff {B : Set ℕ} : B ≤ₜ ∅ ↔ ComputablePred (· ∈ B) := by
  rw [red_iff_turingReducible, ← Set.partrec_oracle_iff, Set.oracle_empty]
  exact ⟨fun h => h.partrec_of_const, fun h => h.turingReducible⟩

/-! ### Computations with finitely many answers -/

/-- The relation between `e, σ, x` and the result of the finite run is computable. -/
lemma primrec_phiFin : Primrec fun p : ℕ × List Bool × ℕ => phiFin p.1 p.2.1 p.2.2 := by
  have h1 : Primrec Bool.toNat := (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq
    fun b => by cases b <;> rfl
  have ha : Primrec₂ answers :=
    Primrec.option_map Primrec.list_getElem? (h1.comp Primrec.snd).to₂
  have h := (Code.primrec_evaln ha).comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
    (Primrec.pair (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.pair ((Primrec.ofNat Code).comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
  exact Primrec.option_map h (Code.Halt.primrec_output.comp Primrec.snd).to₂

/-- A longer sequence gives at least the same results. -/
lemma phiFin_mono {e x y : ℕ} {σ τ : List Bool} (h : σ <+: τ) (hy : phiFin e σ x = some y) :
    phiFin e τ x = some y := by
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hy
  have hE : Set.EqOn (answers σ) (answers τ) (Set.Iio d.use) := fun z hz => by
    have hz' : z < σ.length := lt_of_lt_of_le hz (Code.evaln_use_le hd)
    obtain ⟨ρ, rfl⟩ := h
    simp [answers, List.getElem?_append_left hz']
  exact Option.map_eq_some_iff.2
    ⟨d, Code.evaln_mono h.length_le (Code.evaln_eq_some_of_eqOn hd hE), rfl⟩

@[simp] lemma length_start (A : Set ℕ) (n : ℕ) : (start A n).length = n := by simp [start]

lemma start_getElem? {A : Set ℕ} {n z : ℕ} (h : z < n) : (start A n)[z]? = some (chi A z) := by
  simp [start, h]

lemma begins_start (A : Set ℕ) (n : ℕ) : Begins (start A n) A := by
  intro z b hb
  have hz : z < n := by simpa using (List.getElem?_eq_some_iff.1 hb).1
  simpa [start_getElem? hz] using hb.symm

lemma Begins.eq_start {A : Set ℕ} {σ : List Bool} (h : Begins σ A) : σ = start A σ.length := by
  refine List.ext_getElem? fun z => ?_
  rcases lt_or_ge z σ.length with hz | hz
  · rw [start_getElem? hz, List.getElem?_eq_getElem hz, h z _ (List.getElem?_eq_getElem hz)]
  · rw [List.getElem?_eq_none hz, List.getElem?_eq_none (by simpa using hz)]

lemma start_prefix (A : Set ℕ) {m n : ℕ} (h : m ≤ n) : start A m <+: start A n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨((List.range k).map (m + ·)).map (chi A), by simp [start, List.range_add]⟩

/-- With the oracle `A` the beginnings of `χ_A` are computable. -/
lemma computableIn_start (A : Set ℕ) : ComputableIn {A.oracle} (start A) := by
  have h : ComputableIn {A.oracle} (chi A) :=
    red_iff_computableIn.1 (red_iff_turingReducible.2 (.refl _))
  have h2 : ComputableIn₂ {A.oracle} fun (_ : ℕ) z => chi A z := h.comp ComputableIn.snd
  exact h2.list_range_map.comp (ComputableIn.id.pair ComputableIn.id)

/-- With the oracle `A` one can run any program on any input with longer and longer beginnings of
`χ_A`. -/
lemma computableIn_phiFin_start {α : Type*} [Primcodable α] (A : Set ℕ) {e x : α → ℕ}
    (he : ComputableIn {A.oracle} e) (hx : ComputableIn {A.oracle} x) :
    ComputableIn₂ {A.oracle} fun a k => phiFin (e a) (start A k) (x a) :=
  primrec_phiFin.computableIn.comp ((he.comp .fst).pair
    (((computableIn_start A).comp .snd).pair (hx.comp .fst)))

/-- A search that is computable with the oracle `A` lists its domain. -/
lemma listable_search {A : Set ℕ} {β : Type*} [Primcodable β] {f : ℕ → ℕ → Option β}
    (hf : ComputableIn₂ {A.oracle} f) : Listable {x | ∃ k, (f x k).isSome} A := by
  obtain ⟨e, he⟩ := exists_phi (RecursiveIn.iff_nat_map_encode.1 (RecursiveIn.rfindOpt hf))
  refine ⟨e, fun x => ?_⟩
  rw [he]
  simp only [Set.mem_ofPred_eq, Part.map_Dom, Nat.rfindOpt_dom, Option.isSome_iff_exists,
    Option.mem_def]

/-- Listable in `∅` is the same as listable without an oracle. -/
lemma listable_empty_iff {A : Set ℕ} : Listable A ∅ ↔ REPred (· ∈ A) := by
  constructor
  · rintro ⟨e, he⟩
    have h : Partrec (phi ∅ e) := by
      have := recursiveIn_phi ∅ e
      rw [Set.oracle_empty] at this
      exact (RecursiveIn.iff_nat.2 this).partrec_of_const
    exact h.dom_re.of_eq fun x => (he x).symm
  · intro h
    have hp : Partrec fun n => (Part.assert (n ∈ A) fun _ => Part.some ()).map fun _ => 0 :=
      h.map (Computable.const 0).to₂
    obtain ⟨e, he⟩ := exists_phi (A := ∅) (RecursiveIn.iff_nat.1 hp.recursiveIn)
    exact ⟨e, fun x => by simp [he, Part.assert]⟩

end Arche.Lessons.Degrees.Shared
