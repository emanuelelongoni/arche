import Arche.Lessons.Astra.FldFormulas2.Codes

/-! Pointwise finite lists. Number the earlier entries backwards, beginning
with index zero for the most recent. An out-of-range reference admits no
run. The two inputs to an operation refer to the same list of values, so
a repeated reference uses the same choice of sign or logarithm. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas2.Runs

open Set Metric Filter Topology
open scoped unitInterval
open ThinSets Codes Shared

inductive Instr (n : ℕ) (C P : Type)
  | const (x : C)
  | letter (i : Fin n)
  | add (j k : ℕ)
  | sub (j k : ℕ)
  | mul (j k : ℕ)
  | div (j k : ℕ)
  | entire (p : P) (j : ℕ)
  | root (m j : ℕ)
  | log (j : ℕ)
  deriving Countable

variable {n : ℕ} {a : Space n} {Q : Set ℂ} {Φ : Set Fn} {x y : ℂ}

inductive One (a : Space n) (us : List ℂ) : Instr n Q Φ → ℂ → Prop
  | const (x : Q) : One a us (.const x) x
  | letter (i : Fin n) : One a us (.letter i) (a i)
  | add {j k x y} : us[j]? = some x → us[k]? = some y →
      One a us (.add j k) (x + y)
  | sub {j k x y} : us[j]? = some x → us[k]? = some y →
      One a us (.sub j k) (x - y)
  | mul {j k x y} : us[j]? = some x → us[k]? = some y →
      One a us (.mul j k) (x * y)
  | div {j k x y} : us[j]? = some x → us[k]? = some y → y ≠ 0 →
      One a us (.div j k) (x / y)
  | entire (p : Φ) {j x} : us[j]? = some x → One a us (.entire p j) (p.val x)
  | root {m j x y} : m ≠ 0 → us[j]? = some x → y ^ m = x → One a us (.root m j) y
  | log {j x y} : us[j]? = some x → Complex.exp y = x → One a us (.log j) y

inductive Run (a : Space n) : List (Instr n Q Φ) → List ℂ → Prop
  | nil : Run a [] []
  | cons {L us i x} : Run a L us → One a us i x → Run a (i :: L) (x :: us)

def Value (Q : Set ℂ) (Φ : Set Fn) (a : Space n) (x : ℂ) :=
  ∃ (L : List (Instr n Q Φ)) (us : List ℂ), Run a L (x :: us)

variable {L K : List (Instr n Q Φ)} {us vs : List ℂ} {i : Instr n Q Φ}

/-- Every single run, including singular input and zero radicals,
has a pointwise witness among the analytic representatives. -/
lemma Run.matches (h : Run a L us) (e : ∀ p ∈ Φ, Differentiable ℂ p) :
    ∀ x ∈ us, Match Q Φ a x := by
  induction h with
  | nil => simp
  | @cons L us i x _ step ih =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl | m
    · have get {j : ℕ} {u : ℂ} (hj : us[j]? = some u) := ih u (List.mem_of_getElem? hj)
      cases step with
      | const z => exact .const z
      | letter i => exact .letter i
      | add j k => exact (get j).add (get k)
      | sub j k => exact (get j).sub (get k)
      | mul j k => exact (get j).mul (get k)
      | div j k nz => exact (get j).div (get k) nz
      | entire p j => exact (get j).entire p (e _ p.2)
      | root hm j eq => exact (get j).root hm eq
      | log j eq => exact (get j).log eq
    · exact ih y m

lemma One.append (s : One a us i x) (vs : List ℂ) : One a (us ++ vs) i x := by
  have get {j : ℕ} {u : ℂ} (hj : us[j]? = some u) : (us ++ vs)[j]? = some u := by
    obtain ⟨m, _⟩ := List.getElem?_eq_some_iff.mp hj
    rwa [List.getElem?_append_left m]
  cases s with
  | const z => exact .const z
  | letter i => exact .letter i
  | add j k => exact .add (get j) (get k)
  | sub j k => exact .sub (get j) (get k)
  | mul j k => exact .mul (get j) (get k)
  | div j k nz => exact .div (get j) (get k) nz
  | entire p j => exact .entire p (get j)
  | root hm j eq => exact .root hm (get j) eq
  | log j eq => exact .log (get j) eq

lemma Run.append (r : Run a L us) (s : Run a K vs) : Run a (L ++ K) (us ++ vs) := by
  induction r with
  | nil => exact s
  | cons _ e ih => exact .cons ih (e.append vs)

lemma Value.const (c : Q) : Value Q Φ a c := ⟨_, _, .cons .nil (.const c)⟩

lemma Value.letter (i : Fin n) : Value Q Φ a (a i) := ⟨_, _, .cons .nil (.letter i)⟩

lemma Value.pair (hx : Value Q Φ a x) (hy : Value Q Φ a y) {z : ℂ}
    (op : ∀ {us : List ℂ} {j k : ℕ}, us[j]? = some x → us[k]? = some y →
      ∃ i : Instr n Q Φ, One a us i z) : Value Q Φ a z := by
  obtain ⟨L, us, r⟩ := hx
  obtain ⟨K, vs, s⟩ := hy
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp (show y ∈ (x :: us) ++ (y :: vs) from
    List.mem_append.mpr (.inr List.mem_cons_self))
  obtain ⟨i, hi⟩ := op (j := 0) rfl hk
  exact ⟨_, _, .cons (r.append s) hi⟩

lemma Value.add (hx : Value Q Φ a x) (hy : Value Q Φ a y) :
    Value Q Φ a (x + y) :=
  hx.pair hy fun j k => ⟨_, .add j k⟩

lemma Value.sub (hx : Value Q Φ a x) (hy : Value Q Φ a y) :
    Value Q Φ a (x - y) :=
  hx.pair hy fun j k => ⟨_, .sub j k⟩

lemma Value.mul (hx : Value Q Φ a x) (hy : Value Q Φ a y) :
    Value Q Φ a (x * y) :=
  hx.pair hy fun j k => ⟨_, .mul j k⟩

lemma Value.div (hx : Value Q Φ a x) (hy : Value Q Φ a y) (nz : y ≠ 0) :
    Value Q Φ a (x / y) :=
  hx.pair hy fun j k => ⟨_, .div j k nz⟩

lemma Value.entire (hx : Value Q Φ a x) (p : Φ) : Value Q Φ a (p.val x) := by
  obtain ⟨L, us, r⟩ := hx
  exact ⟨_, _, .cons r (.entire p (j := 0) rfl)⟩

lemma Value.root (hx : Value Q Φ a x) {m : ℕ} (hm : m ≠ 0) (e : y ^ m = x) :
    Value Q Φ a y := by
  obtain ⟨L, us, r⟩ := hx
  exact ⟨_, _, .cons r (.root (j := 0) hm rfl e)⟩

lemma Value.log (hx : Value Q Φ a x) (e : Complex.exp y = x) : Value Q Φ a y := by
  obtain ⟨L, us, r⟩ := hx
  exact ⟨_, _, .cons r (.log (j := 0) rfl e)⟩

end Arche.Lessons.Astra.FldFormulas2.Runs
