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

private lemma birth {f : F} {e : E} (h : Chosen N f e) : Born N e := by
  obtain ⟨r, hr, he, hlast, _⟩ := h
  have closed := (valid N hr).1
  refine ⟨r, closed, hlast, ?_, ?_⟩
  · intro s hs hm
    have hz : s e = 0 := Classical.byContradiction fun h => (lt_irrefl _) (hs e h)
    have kill : ∀ u ∈ rims N (N.edge e + 1), u e = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨g, hg, rfl⟩ := hv
        by_contra ne
        have := N.earlier g e ne
        omega
      | zero => rfl
      | add u v _ _ hu hv => simp [hu, hv]
      | smul a u _ hu => simp [hu]
    exact he (by simpa [hz] using kill _ hm)
  · intro s hs ht
    have one : r e = 1 := (show ∀ x : ZMod 2, x ≠ 0 → x = 1 by decide) _ he
    refine ⟨s e, ⟨N.rounds.sub_mem hs (N.rounds.smul_mem _ closed), ?_⟩, ?_⟩
    · intro a ha
      have neq : N.edge a ≠ N.edge e := by
        intro eq
        obtain rfl := N.edge_inj eq
        exact ha (by simp [one])
      by_contra hge
      have hz : s a = 0 := Classical.byContradiction fun hn => by have := ht a hn; omega
      have hw : r a = 0 := Classical.byContradiction fun hn => by have := hlast a hn; omega
      exact ha (by simp [hz, hw])
    · intro b hb
      have hz : (s - b • r) e = 0 := Classical.byContradiction fun hn => (lt_irrefl _) (hb.2 e hn)
      symm
      simpa [one, sub_eq_zero] using hz

private lemma distinct {f g : F} {e : E} (hlt : N.face f < N.face g)
    (hf : Chosen N f e) (hg : Chosen N g e) : False := by
  obtain ⟨r, hr, he, ht, _⟩ := hf
  obtain ⟨s, hs, he', ht', least⟩ := hg
  have inc : rims N (N.face f) ≤ rims N (N.face g) := by
    apply Submodule.span_mono
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u, hu.trans hlt, rfl⟩
  have killed : r ∈ rims N (N.face g) := by
    have mem : N.rim f ∈ rims N (N.face g) := Submodule.subset_span ⟨f, hlt, rfl⟩
    simpa using (rims N (N.face g)).add_mem (inc hr) mem
  apply least (s - r)
  · unfold Same at hs ⊢
    rw [sub_right_comm]
    exact (rims N (N.face g)).sub_mem hs killed
  intro a ha
  have up : N.edge a < N.edge e + 1 := by
    by_cases h : r a = 0
    · exact ht' a (by simpa [h] using ha)
    · exact ht a h
  by_contra hge
  obtain rfl := N.edge_inj (show N.edge a = N.edge e by omega)
  have unique : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x = y := by decide
  exact ha (sub_eq_zero.mpr (unique _ _ he' he))

theorem certificate :
    (∀ f, Fills N f → ∃ e, Chosen N f e) ∧
    (∀ f e, Chosen N f e → N.edge e < N.face f ∧ Born N e) ∧
    (∀ f g e, Chosen N f e → Chosen N g e → f = g) := by
  refine ⟨fun _ hf => choose N hf, ?_, ?_⟩
  · intro f e h
    refine ⟨?_, birth N h⟩
    obtain ⟨r, hr, he, _⟩ := h
    exact (valid N hr).2 e he
  · intro f g e hf hg
    rcases lt_trichotomy (N.face f) (N.face g) with h | h | h
    · exact (distinct N h hf hg).elim
    · exact N.face_inj h
    · exact (distinct N h hg hf).elim

end Arche.Lessons.Astra.ClaimsHomology1.Bars
