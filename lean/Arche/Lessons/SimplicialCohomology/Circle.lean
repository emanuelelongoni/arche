import Arche.Lessons.SimplicialCohomology.CircleLifts

/-! The homotopy classes of maps `|K| → ℝ/ℤ` are the integral classes of degree 1. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.Circle
open Finset Arche.Lessons.Simplicial.Chains Shared CupFormula CircleMaps CircleLifts
open Arche.Lessons.Morse.Space (space memSpace)
open Arche.Lessons.Morse.TreeSpace (sameClass)
open Arche.Lessons.Simplicial.Components (Vertex edge)

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V}

section occurs
/-- The number `a[u,v]`, and 0 if `{u,v}` is not in `K`. -/
def val (a : (chains ℤ K).Co 1) (u v : V) : ℤ :=
  a (proj ℤ K 1 (word ℤ [u, v]))
lemma val_sx (a : (chains ℤ K).Co 1) (u v : V) (h : [u, v].toFinset ∈ K.faces) :
    val a u v = a (sx ℤ [u, v] rfl h) := congrArg a (proj_val (sx ℤ [u, v] rfl h))
lemma val_self (a : (chains ℤ K).Co 1) (v : V) : val a v v = 0 := by
  rw [val, word_zero ℤ (by simp), map_zero, map_zero]

/-- `a[v',w] = a[v,w] - a[v,v']` for three vertices of a simplex. -/
lemma val_change {a : (chains ℤ K).Co 1} (ha : a ∈ (chains ℤ K).ZC 1) {σ : Finset V}
    (hσ : σ ∈ K.faces) {v v' w : V} (h : v ∈ σ) (h' : v' ∈ σ) (hw : w ∈ σ) :
    val a v' w = val a v w - val a v v' := by
  have hK : [v, v', w].toFinset ∈ K.faces := K.down hσ (by
    intro t
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl) <;> assumption)
  have := Cx.mem_ZC.mp ha (sx ℤ [v, v', w] rfl hK)
  rw [bd_triangle, map_add, map_sub, ← val_sx, ← val_sx, ← val_sx] at this
  linarith

/-- The sum `∑ x(w) a[v,w]`. -/
def φ (a : (chains ℤ K).Co 1) (v : V) (x : space K) : ℝ := ∑ w, x.val w * val a v w

lemma φ_continuous (a : (chains ℤ K).Co 1) (v : V) : Continuous (φ a v) := by
  refine continuous_finsetSum _ fun w _ => ?_
  exact ((continuous_apply w).comp continuous_subtypeVal).mul continuous_const

lemma φ_corner (a : (chains ℤ K).Co 1) (v : V) (w : Vertex K) : φ a v (corner w) = val a v w := by
  rw [φ, sum_eq_single_of_mem w.val (mem_univ _) fun t _ n => by
    rw [show (corner w).val t = 0 from Pi.single_eq_of_ne n _, zero_mul]]
  rw [show (corner w).val w.val = 1 from Pi.single_eq_same _ _, one_mul]

/-- For another vertex the sum changes by an integer. -/
lemma φ_change {a : (chains ℤ K).Co 1} (ha : a ∈ (chains ℤ K).ZC 1) {σ : Finset V}
    (hσ : σ ∈ K.faces) {v v' : V} (h : v ∈ σ) (h' : v' ∈ σ) {x : space K} (hx : x ∈ face K σ) :
    φ a v' x = φ a v x - val a v v' := by
  have total := (memSpace.mp x.property).2.1
  calc φ a v' x = ∑ w, (x.val w * val a v w - x.val w * val a v v') := by
        refine sum_congr rfl fun w _ => ?_
        by_cases hw : w ∈ σ
        · rw [val_change ha hσ h h' hw]; push_cast; ring
        · rw [hx w hw]; ring
    _ = φ a v x - val a v v' := by rw [sum_sub_distrib, ← sum_mul, total, one_mul]; rfl

/-- Step 3. Each cocycle occurs, for a map that is 0 at all vertices and with `g = 0`. -/
theorem occurs {a : (chains ℤ K).Co 1} (ha : a ∈ (chains ℤ K).ZC 1) :
    ∃ f : C(space K, S1), Chosen f 0 ∧ Describes f 0 a := by
  let F : space K → S1 := fun x => (φ a (supp_ne x).choose x : S1)
  have eq : ∀ σ ∈ K.faces, ∀ v ∈ σ, ∀ x ∈ face K σ, F x = (φ a v x : S1) := by
    intro σ hσ v hv x hx
    refine sameClass.mpr ⟨-val a v (supp_ne x).choose, ?_⟩
    rw [φ_change ha hσ hv (supp_sub hx (supp_ne x).choose_spec) hx]
    push_cast; ring
  have cont : Continuous ((↑) : ℝ → S1) := AddCircle.continuous_mk' 1
  have cF : Continuous F := glue fun σ hσ => by
    rcases σ.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · intro x hx
      exact absurd ((supp_ne x).mono (supp_sub hx)) (by simp)
    · exact (cont.comp (φ_continuous a v)).continuousOn.congr fun x hx => eq σ hσ v hv x hx
  refine ⟨⟨F, cF⟩, fun v => ?_, describes_of fun u v hK => ⟨φ a u, ⟨(φ_continuous a u).continuousOn,
    fun x hx => (eq _ hK u.val (by simp) x hx).symm⟩, ?_⟩⟩
  · change ((0 : ℝ) : S1) = F (corner v)
    rw [eq _ v.property v.val (mem_singleton_self _) _ (corner_mem (mem_singleton_self _)),
      φ_corner, val_self, Int.cast_zero]
  · rw [φ_corner, φ_corner, val_self, val_sx a _ _ hK]
    simp
end occurs

/-- Homotopy is an equivalence relation on the maps `|K| → ℝ/ℤ`. -/
def homotopy (K : Complex V) : Setoid C(space K, S1) :=
  ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

/-- top.cohomology.circle.proof. `K` is any finite complex, also an empty one. For `f : |K| → ℝ/ℤ` and
real numbers `g(v)` with `f(v) = g(v) + ℤ` there are continuous real lifts on all edges, and there is
exactly one integral cochain `a` with `a[u,v] = (L(v) - L(u)) - (g(v) - g(u))` for all edges `[u,v]`
and all lifts `L` on them. It is a cocycle. There is a bijection between the homotopy classes of maps
and `H¹(K;ℤ)` that sends the class of `f` to the class of `a`, for each choice of `g`, and sums to
sums. -/
theorem circle (K : Complex V) :
    (∀ (f : C(space K, S1)) (g : Vertex K → ℝ), Chosen f g →
      (∀ u v : Vertex K, ({u.val, v.val} : Finset V) ∈ K.faces → ∃ L, IsLift f {u.val, v.val} L) ∧
      ∃! a : (chains ℤ K).Co 1, Describes f g a) ∧
    (∀ f : C(space K, S1), ∃ g, Chosen f g) ∧
    ∃ Φ : Quotient (homotopy K) ≃ (chains ℤ K).HC 1,
      (∀ (f : C(space K, S1)) (g : Vertex K → ℝ) (a : (chains ℤ K).Co 1), Chosen f g →
        Describes f g a → ∃ ha : a ∈ (chains ℤ K).ZC 1, Φ (Quotient.mk _ f) = Cx.ccl ⟨a, ha⟩) ∧
      ∀ f f' : C(space K, S1), Φ (Quotient.mk _ (f + f')) =
        Φ (Quotient.mk _ f) + Φ (Quotient.mk _ f') := by
  refine ⟨fun f g hg => ⟨fun u v h => ?_, ?_⟩, exists_chosen, ?_⟩
  · obtain ⟨L, hL, _⟩ := lift f h u (by simp) (g u) (hg u)
    exact ⟨L, hL⟩
  · obtain ⟨a, ha⟩ := describes_exists hg
    exact ⟨a, ha, fun a' h' => describes_unique hg h' ha⟩
  · let Φ : Quotient (homotopy K) → (chains ℤ K).HC 1 :=
      Quotient.lift cls fun f f' h => (homotopic_iff f f').mp h
    have inj : Function.Injective Φ := by
      intro x y
      induction x using Quotient.inductionOn with | _ f =>
      induction y using Quotient.inductionOn with | _ f' =>
      exact fun h => Quotient.sound ((homotopic_iff f f').mpr h)
    have onto : Function.Surjective Φ := by
      intro y
      obtain ⟨⟨a, ha⟩, rfl⟩ := Cx.ccl_onto y
      obtain ⟨f, hf, h⟩ := occurs ha
      exact ⟨Quotient.mk _ f, cls_eq hf h⟩
    exact ⟨Equiv.ofBijective Φ ⟨inj, onto⟩, fun f g a hg h => ⟨describes_cocycle hg h, cls_eq hg h⟩,
      cls_add⟩
end Arche.Lessons.SimplicialCohomology.Circle
