import Arche.Lessons.SimplicialCohomology.Shared

/-! Two chain maps that send each simplex into the same acyclic piece are homotopic. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Carriers
open Arche.Lessons.Simplicial.Chains Shared

universe u
variable {R : Type} [CommRing R] {V : Type} [Finite V] [DecidableEq V]

/-- Pieces `D_σ` of an augmented complex `D`, one for each simplex `σ` of `K`: subcomplexes that
grow with `σ` and for which `⋯ → (D_σ)_1 → (D_σ)_0 → R → 0` is exact. -/
structure Pieces (K : Complex V) (D : Cx.{u} R) where
  ε : D.X 0 →ₗ[R] R
  aug : ∀ x, ε (D.bd 0 x) = 0
  P : Finset V → ∀ n, Submodule R (D.X n)
  sub : ∀ σ ∈ K.faces, σ.Nonempty → ∀ n, ∀ x ∈ P σ (n+1), D.bd n x ∈ P σ n
  mono : ∀ σ ∈ K.faces, ∀ τ ∈ K.faces, σ.Nonempty → σ ⊆ τ → ∀ n, P σ n ≤ P τ n
  onto : ∀ σ ∈ K.faces, σ.Nonempty → ∀ r, ∃ x ∈ P σ 0, ε x = r
  low : ∀ σ ∈ K.faces, σ.Nonempty → ∀ x ∈ P σ 0, ε x = 0 → ∃ y ∈ P σ 1, D.bd 0 y = x
  high : ∀ σ ∈ K.faces, σ.Nonempty → ∀ n, ∀ x ∈ P σ (n+1), D.bd n x = 0 →
    ∃ y ∈ P σ (n+2), D.bd (n+1) y = x

variable {K : Complex V} {D : Cx.{u} R}

/-- `h` sends each oriented simplex on `σ` into the piece of `σ`. -/
def Carried (Q : Pieces K D) {n m : ℕ} (h : (chains R K).X n →ₗ[R] D.X m) : Prop :=
  ∀ (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Nodup →
    h (sx R l hl hK) ∈ Q.P l.toFinset m

/-- `φ` sends each vertex to an element with the augmentation 1. -/
def Unital (Q : Pieces K D) (φ : Cx.Hom (chains R K) D) : Prop :=
  ∀ (v : V) (hv : [v].toFinset ∈ K.faces), Q.ε (φ.f 0 (sx R [v] rfl hv)) = 1

omit [Finite V] in
lemma ne {n : ℕ} {l : List V} (hl : l.length = n+1) : l.toFinset.Nonempty := by
  rw [List.toFinset_nonempty_iff]; rintro rfl; simp at hl

/-- A linear map with prescribed properties on the oriented simplices, chosen on a basis. -/
lemma choose_on_basis (Q : Pieces K D) {n m : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    (b : D.X m →ₗ[R] M) (c : (chains R K).X n →ₗ[R] M)
    (ex : ∀ (l : List V) (hl : l.length = n+1) (hK : l.toFinset ∈ K.faces), l.Nodup →
      ∃ d ∈ Q.P l.toFinset m, b d = c (sx R l hl hK)) :
    ∃ h : (chains R K).X n →ₗ[R] D.X m, Carried Q h ∧ ∀ x, b (h x) = c x := by
  obtain ⟨e, he⟩ := someBasis R K n
  choose g hg hb using fun s : {s : Finset V // s ∈ K.faces ∧ s.card = n+1} =>
    ex s.val.toList (by simpa using s.property.2) (by simpa using s.property.1) s.val.nodup_toList
  refine ⟨e.constr R g, ?_, ?_⟩
  · intro l hl hK hn
    let s : {s : Finset V // s ∈ K.faces ∧ s.card = n+1} :=
      ⟨l.toFinset, hK, (List.toFinset_card_of_nodup hn).trans hl⟩
    have val : e.constr R g (e s) ∈ Q.P l.toFinset m := by
      rw [e.constr_basis]
      simpa [s] using hg s
    rw [he] at val
    have perm : l.Perm s.val.toList :=
      (List.perm_ext_iff_of_nodup hn s.val.nodup_toList).mpr (by simp [s])
    rcases sx_perm (R := R) perm hl hK (by simpa using s.property.2) (by simpa using s.property.1) with w | w
    · rwa [w]
    · rw [w, map_neg]
      exact Submodule.neg_mem _ val
  · intro x
    refine LinearMap.congr_fun (f := b.comp (e.constr R g)) (e.ext fun s => ?_) x
    rw [LinearMap.comp_apply, e.constr_basis, hb, he]

variable (Q : Pieces K D) (φ ψ : Cx.Hom (chains R K) D)

/-- Step 1. The value on a vertex. -/
lemma vertices (hφ : Carried Q (φ.f 0)) (hψ : Carried Q (ψ.f 0))
    (uφ : Unital Q φ) (uψ : Unital Q ψ) :
    ∃ h : (chains R K).X 0 →ₗ[R] D.X 1, Carried Q h ∧
      ∀ x, D.bd 0 (h x) = (φ.f 0 - ψ.f 0) x := by
  refine choose_on_basis Q (D.bd 0) (φ.f 0 - ψ.f 0) fun l hl hK hn => ?_
  obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
  refine Q.low _ hK (ne hl) _ (Submodule.sub_mem _ (hφ _ hl hK hn) (hψ _ hl hK hn)) ?_
  rw [LinearMap.sub_apply, map_sub, uφ v hK, uψ v hK, sub_self]

/-- What Step 2 has to know about the last map: it is carried, and `∂h = φ - ψ` on boundaries. -/
def Good (n : ℕ) (h : (chains R K).X n →ₗ[R] D.X (n+1)) : Prop :=
  Carried Q h ∧ ∀ y, D.bd n (h ((chains R K).bd n y)) =
    φ.f n ((chains R K).bd n y) - ψ.f n ((chains R K).bd n y)

/-- Step 2. From one dimension to the next. The obstruction `c` is a cycle of the piece. -/
lemma next (n : ℕ) (hφ : Carried Q (φ.f (n+1))) (hψ : Carried Q (ψ.f (n+1)))
    (h : (chains R K).X n →ₗ[R] D.X (n+1)) (hh : Good Q φ ψ n h) :
    ∃ h' : (chains R K).X (n+1) →ₗ[R] D.X (n+2), Good Q φ ψ (n+1) h' ∧
      ∀ x, D.bd (n+1) (h' x) + h ((chains R K).bd n x) = φ.f (n+1) x - ψ.f (n+1) x := by
  let c := φ.f (n+1) - ψ.f (n+1) - h.comp ((chains R K).bd n)
  have closed (x) : D.bd n (c x) = 0 := by
    change D.bd n (φ.f (n+1) x - ψ.f (n+1) x - h ((chains R K).bd n x)) = 0
    rw [map_sub, map_sub, φ.comm, ψ.comm, hh.2, sub_self]
  obtain ⟨h', car, eq⟩ := choose_on_basis Q (D.bd (n+1)) c fun l hl hK hn => by
    refine Q.high _ hK (ne hl) n _ ?_ (closed _)
    refine Submodule.sub_mem _ (Submodule.sub_mem _ (hφ _ hl hK hn) (hψ _ hl hK hn)) ?_
    refine mem_of_simplex hK h _ (fun u hu hu' un us => ?_) _ (bd_simplex l hl hK)
    exact Q.mono _ hu' _ hK (ne hu) us _ (hh.1 u hu hu' un)
  refine ⟨h', ⟨car, fun y => ?_⟩, fun x => ?_⟩
  · rw [eq]
    change φ.f (n+1) _ - ψ.f (n+1) _ - h ((chains R K).bd n _) = _
    rw [(chains R K).sq, map_zero, sub_zero]
  · rw [eq]
    exact sub_add_cancel _ _

/-- The choice for one dimension after the other. -/
lemma choice {X : ℕ → Type*} (I : ∀ n, X n → Prop) (S : ∀ n, X n → X (n+1) → Prop)
    (start : ∃ x, I 0 x) (step : ∀ n x, I n x → ∃ y, I (n+1) y ∧ S n x y)
    (T : X 0 → Prop) (hT : ∀ x, I 0 x → T x) :
    ∃ f : ∀ n, X n, (∀ n, I n (f n)) ∧ (∀ n, S n (f n) (f (n+1))) ∧ T (f 0) := by
  let f : ∀ n, {x : X n // I n x} := fun n => Nat.rec ⟨start.choose, start.choose_spec⟩
    (fun n x => ⟨(step n x.val x.property).choose, (step n x.val x.property).choose_spec.1⟩) n
  exact ⟨fun n => (f n).val, fun n => (f n).property,
    fun n => (step n (f n).val (f n).property).choose_spec.2, hT _ (f 0).property⟩

/-- Steps 1 and 2 together. -/
lemma homotopy (hφ : ∀ n, Carried Q (φ.f n)) (hψ : ∀ n, Carried Q (ψ.f n))
    (uφ : Unital Q φ) (uψ : Unital Q ψ) :
    ∃ h : Cx.Hty φ ψ, ∀ n, Carried Q (h.h n) := by
  obtain ⟨h₀, c₀, e₀⟩ := vertices Q φ ψ (hφ 0) (hψ 0) uφ uψ
  let Start (n : ℕ) (h : (chains R K).X n →ₗ[R] D.X (n+1)) : Prop :=
    Good Q φ ψ n h ∧ (∀ e : n = 0, HEq h h₀)
  obtain ⟨h, a, b, c⟩ := choice (X := fun n => (chains R K).X n →ₗ[R] D.X (n+1)) Start
    (fun n h h' => ∀ x, D.bd (n+1) (h' x) + h ((chains R K).bd n x) =
      φ.f (n+1) x - ψ.f (n+1) x)
    ⟨h₀, ⟨c₀, fun y => e₀ _⟩, fun _ => HEq.rfl⟩
    (fun n h hh => by
      obtain ⟨h', g, e⟩ := next Q φ ψ n (hφ _) (hψ _) h hh.1
      exact ⟨h', ⟨g, fun e => by omega⟩, e⟩)
    (fun h => h = h₀) (fun h hh => eq_of_heq (hh.2 rfl))
  exact ⟨⟨h, fun x => by rw [c]; exact e₀ x, b⟩, fun n => (a n).1.1⟩

/-- Step 3 for homology, for any two homotopic maps. -/
lemma sameH {C : Cx.{0} R} {φ ψ : Cx.Hom C D} (h : Cx.Hty φ ψ) (n : ℕ) :
    φ.onH n = ψ.onH n := by
  ext z
  change Cx.hcl _ = Cx.hcl _
  rw [Cx.hcl_eq]
  refine ⟨h.h n z.val, ?_⟩
  cases n with
  | zero => exact h.low z.val
  | succ n =>
    have := h.high n z.val
    rwa [show C.bd n z.val = 0 from z.property, map_zero, add_zero] at this

/-- Step 3 for the cohomology of the linear functions: `fφ - fψ = δ(fh)`. -/
lemma sameHC {C : Cx.{0} R} {φ ψ : Cx.Hom C D} (h : Cx.Hty φ ψ) (n : ℕ) :
    φ.onHC n = ψ.onHC n := by
  ext z
  change Cx.ccl _ = Cx.ccl _
  rw [Cx.ccl_eq]
  have cl := Cx.mem_ZC.mp z.property
  cases n with
  | zero =>
    refine (Submodule.mem_bot R).mpr ?_
    ext x
    change z.val (φ.f 0 x) - z.val (ψ.f 0 x) = 0
    rw [← map_sub, ← h.low, cl]
  | succ n =>
    refine ⟨z.val.comp (h.h n), ?_⟩
    ext x
    change z.val (h.h n (C.bd n x)) = z.val (φ.f (n+1) x) - z.val (ψ.f (n+1) x)
    rw [← map_sub, ← h.high, map_add, cl, zero_add]

/-- top.cohomology.carriers.proof. Two chain maps from the simplices of `K` to `D` that send each
oriented simplex into the same acyclic piece, and vertices to elements of augmentation 1, are
homotopic by an `h` that respects the pieces. They induce the same maps on homology and on the
cohomology of the linear functions. -/
theorem carriers (Q : Pieces K D) (φ ψ : Cx.Hom (chains R K) D)
    (hφ : ∀ n, Carried Q (φ.f n)) (hψ : ∀ n, Carried Q (ψ.f n))
    (uφ : Unital Q φ) (uψ : Unital Q ψ) :
    (∃ h : ∀ n, (chains R K).X n →ₗ[R] D.X (n+1),
      (∀ x, D.bd 0 (h 0 x) = φ.f 0 x - ψ.f 0 x) ∧
      (∀ n x, D.bd (n+1) (h (n+1) x) + h n ((chains R K).bd n x) =
        φ.f (n+1) x - ψ.f (n+1) x) ∧
      ∀ n, Carried Q (h n)) ∧
    (∀ n (x : Arche.Lessons.Simplicial.Chains.H R K false (n+1)),
      φ.onH n (bridge R K n x) = ψ.onH n (bridge R K n x)) ∧
    ∀ n, φ.onHC n = ψ.onHC n := by
  obtain ⟨h, c⟩ := homotopy Q φ ψ hφ hψ uφ uψ
  exact ⟨⟨h.h, h.low, h.high, c⟩, fun n x => by rw [sameH h], sameHC h⟩

end Arche.Lessons.SimplicialCohomology.Carriers
