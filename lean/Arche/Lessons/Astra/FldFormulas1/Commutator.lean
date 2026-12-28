import Arche.Lessons.Astra.FldFormulas1.Continue

/-! A returning prefix leaves at most a change of choice at the next step. -/

noncomputable section
namespace Arche.Lessons.Astra.FldFormulas1.Commutator
open Set Filter Metric
open scoped Topology unitInterval
open Arche.Lessons.Astra.FldFormulas1.Shared
open Arche.Lessons.Astra.FldFormulas1.Continue

variable {a c : ℂ} {r : ℝ} {D A : Set ℂ} {p q : Path a a}
    {N i : ℕ} {u : ℕ → Fn} {s : Steps} {U : ℕ → Family} {f g : Fn}

lemma compose (hp : Home i p u) (hq : Home i q u) :
    Home i (p.trans q) u ∧ Home i p.symm u :=
  ⟨fun j hj => (hp j hj).trans (hq j hj), fun j hj => (hp j hj).symm⟩

lemma through (H : Along p f g) (φ : Fn) (d : Differentiable ℂ φ) :
    Along p (φ ∘ f) (φ ∘ g) := by
  obtain ⟨F, hF, e₀, e₁⟩ := H
  exact ⟨fun t => φ ∘ F t, ⟨fun t => (d.analyticAt _).comp (hF.analytic t),
    fun t => (hF.near t).mono fun _ e => e.fun_comp φ⟩,
    e₀.fun_comp φ, e₁.fun_comp φ⟩

lemma end_step (H : Continues N p s u U) (hi : i < N) :
    ∀ᶠ z in 𝓝 a, (s i).Holds (fun j => U j 1) (U i 1) z := by
  have E := (good_iff.mpr H i hi).2.2 1
  rwa [p.target] at E

lemma returned (hi : i < N) (H : Continues N p s u U) (hp : Home i p u) :
    ∀ j < i, U j 1 =ᶠ[𝓝 a] u j := by
  intro j hj
  obtain ⟨K, e⟩ := H.1 j (hj.trans hi)
  exact Along.unique ⟨U j, K, e, .refl _ _⟩ (hp j hj)

lemma determined (o : IsOpen D) (hu : Formula N D s u) (ha : a ∈ D)
    (hi : i < N) (H : Continues N p s u U) (hp : Home i p u)
    {d : Direct i} (hd : s i = .direct d) :
    Along p (u i) (u i) := by
  have E := end_step H hi
  have e := (hu i hi).2
  rw [hd] at E e
  have e₁ : U i 1 =ᶠ[𝓝 a] d.value (fun j => U j 1) := E.mono fun _ hz => hz.2
  have e₀ : u i =ᶠ[𝓝 a] d.value u :=
    eventuallyEq_of_mem (o.mem_nhds ha) fun z hz => (e z hz).2
  exact ⟨U i, (H.1 i hi).1, (H.1 i hi).2,
    e₁.trans ((value_congr d (returned hi H hp)).trans e₀.symm)⟩

lemma choice (o : IsOpen D) (hu : Formula N D s u) (ha : a ∈ D)
    (hi : i < N) (H : Continues N p s u U) (hp : Home i p u)
    {k : Pick} {j : Fin i} (hk : s i = .pick k j) :
    ∃ w, allowed k w ∧ Along p (u i) (act k w ∘ u i) := by
  have E := end_step H hi
  have e := (hu i hi).2
  rw [hk] at E e
  have e₁ : k.op (U i 1) =ᶠ[𝓝 a] U j 1 := E
  have e₀ : k.op (u i) =ᶠ[𝓝 a] u j := eventuallyEq_of_mem (o.mem_nhds ha) e
  have an := (H.1 i hi).1.analytic 1
  rw [p.target] at an
  obtain ⟨w, hw, hw'⟩ := differ an ((hu i hi).1.analyticOnNhd o _ ha)
    (e₁.trans ((returned hi H hp _ j.isLt).trans e₀.symm))
  exact ⟨w, hw, U i, (H.1 i hi).1, (H.1 i hi).2, hw'⟩

/-- Continuing after the two changes in either order gives the same germ.
Reversing the second traversal gives exactly the last two pieces of the commutator. -/
lemma commute (k : Pick) {x y : ℂ} (hp : Along p f (act k x ∘ f))
    (hq : Along q f (act k y ∘ f)) : Along (comm p q) f f := by
  have pq := hp.trans (through hq _ (act_entire k x))
  have qp := hq.trans (through hp _ (act_entire k y))
  have eq : act k x ∘ act k y ∘ f = act k y ∘ act k x ∘ f := by
    funext z
    cases k <;> simp only [Function.comp_apply, act] <;> ring
  rw [eq] at pq
  have rev := qp.symm
  rw [Path.trans_symm] at rev
  exact pq.trans rev

lemma last (o : IsOpen D) (hu : Formula N D s u) (ha : a ∈ D)
    (hi : i < N) (P : Continues N p s u U) {V : ℕ → Family} (Q : Continues N q s u V)
    (hp : Home i p u) (hq : Home i q u) :
    Home (i+1) (comm p q) u := by
  intro l hl
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with lt | rfl
  · have x := hp l lt
    have y := hq l lt
    exact (x.trans y).trans (x.symm.trans y.symm)
  cases h : s l with
  | direct d =>
    have x := determined o hu ha hi P hp h
    have y := determined o hu ha hi Q hq h
    exact (x.trans y).trans (x.symm.trans y.symm)
  | pick k j =>
    obtain ⟨_, _, x⟩ := choice o hu ha hi P hp h
    obtain ⟨_, _, y⟩ := choice o hu ha hi Q hq h
    exact commute k x y

theorem certificate (hu : Formula N (ball c r) s u) (hA : Avoids N (ball c r) s u A)
    (ha : a ∈ ball c r) (_ha' : a ∉ A) :
    (∀ i ≤ N, ∀ p q : Path a a, Home i p u → Home i q u →
      Home i (p.trans q) u ∧ Home i p.symm u) ∧
    (∀ i < N, ∀ p : Path a a, (∀ t, p t ∉ A) → Home i p u →
      (∃ d, s i = .direct d) → Along p (u i) (u i)) ∧
    (∀ i < N, ∀ p q : Path a a, (∀ t, p t ∉ A) → (∀ t, q t ∉ A) →
      Home i p u → Home i q u → Home (i+1) (comm p q) u) := by
  refine ⟨fun _ _ _ _ hp hq => compose hp hq, ?_, ?_⟩
  · rintro i hi p out hp ⟨d, hd⟩
    obtain ⟨_, H⟩ := hA.2 ha p out
    exact determined isOpen_ball hu ha hi H hp hd
  · intro i hi p q out out' hp hq
    obtain ⟨_, P⟩ := hA.2 ha p out
    obtain ⟨_, Q⟩ := hA.2 ha q out'
    exact last isOpen_ball hu ha hi P Q hp hq

end Arche.Lessons.Astra.FldFormulas1.Commutator
