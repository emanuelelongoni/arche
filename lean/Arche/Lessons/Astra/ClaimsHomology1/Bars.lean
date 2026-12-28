import Mathlib

namespace Arche.Lessons.Astra.ClaimsHomology1.Bars

abbrev Chain (E : Type*) := E → ZMod 2

/-- A filtered net in chain form. The round space may be any subspace
containing the face boundaries (in particular the kernel of incidence). -/
structure Net (E F : Type*) where
  edge : E → ℕ
  face : F → ℕ
  edge_inj : Function.Injective edge
  face_inj : Function.Injective face
  rounds : Submodule (ZMod 2) (Chain E)
  rim : F → Chain E
  closed : ∀ f, rim f ∈ rounds
  earlier : ∀ f e, rim f e ≠ 0 → edge e < face f

variable {E F : Type*} (N : Net E F)

def Before (k : ℕ) (r : Chain E) := ∀ e, r e ≠ 0 → N.edge e < k

def rims (k : ℕ) : Submodule (ZMod 2) (Chain E) :=
  Submodule.span (ZMod 2) {r | ∃ f, N.face f < k ∧ N.rim f = r}

def Fills (f : F) := N.rim f ∉ rims N (N.face f)

def Same (f : F) (r : Chain E) := r - N.rim f ∈ rims N (N.face f)

/-- A representative containing e, no later edge, and no equivalent
representative strictly before e. -/
def Chosen (f : F) (e : E) :=
  ∃ r, Same N f r ∧ r e ≠ 0 ∧ Before N (N.edge e + 1) r ∧
    ∀ s, Same N f s → ¬ Before N (N.edge e) s

/-- Exactly one new independent class. Every round has a unique bit
modulo the older rounds, and neither bit is lost on adding existing rims. -/
def Born (e : E) :=
  ∃ r ∈ N.rounds, Before N (N.edge e + 1) r ∧
    (∀ s, Before N (N.edge e) s → r - s ∉ rims N (N.edge e + 1)) ∧
    ∀ s ∈ N.rounds, Before N (N.edge e + 1) s →
      ∃! b : ZMod 2, s - b • r ∈ N.rounds ∧ Before N (N.edge e) (s - b • r)

private lemma supported (k : ℕ) {r : Chain E} (hr : r ∈ rims N k) :
    r ∈ N.rounds ∧ Before N k r := by
  induction hr using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, hf, rfl⟩ := hu
    exact ⟨N.closed f, fun e he => (N.earlier f e he).trans hf⟩
  | zero => exact ⟨N.rounds.zero_mem, by simp [Before]⟩
  | add u v _ _ hu hv =>
    refine ⟨N.rounds.add_mem hu.1 hv.1, fun e he => ?_⟩
    by_cases h : u e = 0
    · exact hv.2 e (by simpa [h] using he)
    · exact hu.2 e h
  | smul a u _ hu =>
    refine ⟨N.rounds.smul_mem a hu.1, fun e he => hu.2 e ?_⟩
    intro hz
    exact he (by simp [hz])

private lemma valid {f : F} {r : Chain E} (h : Same N f r) :
    r ∈ N.rounds ∧ Before N (N.face f) r := by
  obtain ⟨hr, ho⟩ := supported N _ h
  refine ⟨by simpa using N.rounds.add_mem hr (N.closed f), fun e he => ?_⟩
  by_cases h0 : N.rim f e = 0
  · exact ho e (by simpa [h0] using he)
  · exact N.earlier f e h0

private lemma choose {f : F} (hf : Fills N f) : ∃ e, Chosen N f e := by
  classical
  have hex : ∃ k : ℕ, ∃ r, Same N f r ∧ Before N (k+1) r :=
    ⟨N.face f, N.rim f, by simp [Same], fun e h => Nat.lt_succ_of_lt (N.earlier f e h)⟩
  let k := Nat.find hex
  obtain ⟨r, hr, hlast⟩ := Nat.find_spec hex
  have minimal (s : Chain E) (hs : Same N f s) : ¬ Before N k s := by
    intro hb
    by_cases hk : k = 0
    · have hzero : s = 0 := by
        ext e
        by_contra he
        exact (Nat.not_lt_zero _) (hk ▸ hb e he : N.edge e < 0)
      rw [hzero] at hs
      exact hf (by simpa [Same] using hs)
    have smaller : k ≤ k - 1 :=
      Nat.find_min' hex ⟨s, hs, by rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]⟩
    omega
  have h := minimal r hr
  unfold Before at h
  push Not at h
  obtain ⟨e, he, hge⟩ := h
  have hlt : N.edge e < k+1 := hlast e he
  refine ⟨e, r, hr, he, ?_⟩
  rw [show N.edge e = k by omega]
  exact ⟨hlast, minimal⟩
