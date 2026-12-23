import Arche.Lessons.SimplicialCohomology.CupFormula
import Arche.Lessons.SimplicialCohomology.ReducedChains
import Arche.Lessons.Morse.TreeSpace
import Arche.Lessons.Coverings.HomotopyLifting

/-! Real lifts of a map `|K| → ℝ/ℤ` on the simplices of `K`, the cocycle that compares them on the
edges, and the map that belongs to a cocycle. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.CircleMaps
open Finset Arche.Lessons.Simplicial.Chains Shared CupFormula
open Arche.Lessons.Morse.Space (space memSpace)
open Arche.Lessons.Morse.TreeSpace (sameClass)
open Arche.Lessons.Simplicial.Components (Vertex edge)

local notation "I" => unitInterval

/-- The circle `ℝ/ℤ`. -/
abbrev S1 := AddCircle (1 : ℝ)

variable {V : Type} [Fintype V] [LinearOrder V] {K : Complex V}

section simplices
/-- The vertex `v` as a point of `|K|`. -/
def corner (v : Vertex K) : space K := ⟨Pi.single v.val 1, memSpace.mpr
  ⟨fun w => by by_cases h : w = v.val <;> simp [h], by simp, {v.val}, v.property, fun w hw => by
    rw [Pi.single_eq_of_ne (by simpa using hw)]⟩⟩

variable (K) in
/-- The points of `|K|` on the simplex `σ`. -/
def face (σ : Finset V) : Set (space K) := {x | ∀ v, v ∉ σ → x.val v = 0}

omit [LinearOrder V] in
lemma face_mono {σ τ : Finset V} (h : σ ⊆ τ) : face K σ ⊆ face K τ :=
  fun _ hx v hv => hx v fun g => hv (h g)

lemma corner_mem {v : Vertex K} {σ : Finset V} (h : v.val ∈ σ) : corner v ∈ face K σ :=
  fun w hw => Pi.single_eq_of_ne (fun (e : w = v.val) => hw (e ▸ h)) _

omit [LinearOrder V] in
/-- The point of the segment from `x` to `y`. A simplex contains with `x` and `y` the segment. -/
lemma mix_mem {σ : Finset V} (hσ : σ ∈ K.faces) {x y : space K} (hx : x ∈ face K σ)
    (hy : y ∈ face K σ) (s : I) :
    (fun v => (1 - s.val) * x.val v + s.val * y.val v) ∈ space K := by
  refine memSpace.mpr ⟨fun v => ?_, ?_, σ, hσ, fun v hv => by rw [hx v hv, hy v hv]; simp⟩
  · have := s.property.1
    have := sub_nonneg.mpr s.property.2
    have := (memSpace.mp x.property).1 v
    have := (memSpace.mp y.property).1 v
    positivity
  · rw [sum_add_distrib, ← mul_sum, ← mul_sum, (memSpace.mp x.property).2.1,
      (memSpace.mp y.property).2.1]
    ring

/-- `L` is a continuous real function on the simplex `σ` with `f = L + ℤ` there. -/
def IsLift (f : C(space K, S1)) (σ : Finset V) (L : space K → ℝ) : Prop :=
  ContinuousOn L (face K σ) ∧ ∀ x ∈ face K σ, (L x : S1) = f x

omit [LinearOrder V] in
lemma IsLift.mono {f : C(space K, S1)} {σ τ : Finset V} {L : space K → ℝ} (h : IsLift f τ L)
    (g : σ ⊆ τ) : IsLift f σ L :=
  ⟨h.1.mono (face_mono g), fun x hx => h.2 x (face_mono g hx)⟩

omit [LinearOrder V] in
/-- Two lifts on a simplex differ by a constant. -/
lemma constant {f : C(space K, S1)} {σ : Finset V} (hσ : σ ∈ K.faces) {L L' : space K → ℝ}
    (h : IsLift f σ L) (h' : IsLift f σ L') {x y : space K} (hx : x ∈ face K σ)
    (hy : y ∈ face K σ) : L x - L' x = L y - L' y := by
  let p : I → space K := fun s => ⟨_, mix_mem hσ hx hy s⟩
  have cp : Continuous p := Continuous.subtype_mk (by fun_prop) _
  have mp : ∀ s, p s ∈ face K σ := fun s v hv => by
    change (1 - s.val) * x.val v + s.val * y.val v = 0
    rw [hx v hv, hy v hv]; simp
  have key := Arche.Lessons.Morse.TreeSpace.integral (ψ := fun s => L (p s) - L' (p s))
    ((h.1.comp_continuous cp mp).sub (h'.1.comp_continuous cp mp))
    (fun s => sameClass.mp ((h.2 _ (mp s)).trans (h'.2 _ (mp s)).symm)) 0 1
  have p0 : p 0 = x := Subtype.ext (by funext v; simp [p])
  have p1 : p 1 = y := Subtype.ext (by funext v; simp [p])
  simpa only [p0, p1] using key

/-- On a simplex `f` has a continuous real lift with a given value at a vertex, by
top.coverings.homotopy-lifting: `f` is contracted along the segments to this vertex. -/
lemma lift (f : C(space K, S1)) {σ : Finset V} (hσ : σ ∈ K.faces) (v : Vertex K) (hv : v.val ∈ σ)
    (r : ℝ) (hr : (r : S1) = f (corner v)) : ∃ L, IsLift f σ L ∧ L (corner v) = r := by
  classical
  let q : I × face K σ → space K := fun z => ⟨_, mix_mem hσ (corner_mem hv) z.2.property z.1⟩
  have cq : Continuous q := by
    refine Continuous.subtype_mk (continuous_pi fun w => ?_) _
    have : Continuous fun z : I × face K σ => z.2.val.val w :=
      (continuous_apply w).comp (continuous_subtypeVal.comp (continuous_subtypeVal.comp
        continuous_snd))
    fun_prop
  have q0 : ∀ x, q (0, x) = corner v := fun x => Subtype.ext (by funext w; simp [q])
  have q1 : ∀ x, q (1, x) = x.val := fun x => Subtype.ext (by funext w; simp [q])
  let c : face K σ := ⟨corner v, corner_mem hv⟩
  have qc : ∀ s, q (s, c) = corner v := fun s => Subtype.ext (by
    funext w
    change (1 - s.val) * (corner v).val w + s.val * (corner v).val w = (corner v).val w
    ring)
  obtain ⟨G, ⟨pG, G0⟩, _⟩ := Arche.Lessons.Coverings.HomotopyLifting.lift
    (AddCircle.isCoveringMap_coe (1 : ℝ)) (f.comp ⟨q, cq⟩) (.const _ r) fun x => by
      change (r : S1) = f (q (0, x)); rw [q0, hr]
  have pG : ∀ z, (G z : S1) = f (q z) := fun z => congrFun pG z
  -- at the vertex the lift stays constant
  have G1 : G (1, c) = r := by
    have key := Arche.Lessons.Morse.TreeSpace.integral (ψ := fun s : I => G (s, c) - r)
      (by fun_prop) (fun s => sameClass.mp (by rw [pG, qc, hr])) 1 0
    have := G0 c
    change G (0, c) = r at this
    linarith
  refine ⟨fun x => if h : x ∈ face K σ then G (1, ⟨x, h⟩) else 0, ⟨?_, fun x hx => ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have : (face K σ).domRestrict (fun x => if h : x ∈ face K σ then G (1, ⟨x, h⟩) else 0) =
        fun x => G (1, x) := by
      funext x
      exact dite_eq_left x.property
    rw [this]; fun_prop
  · beta_reduce
    rw [dite_eq_left hx, pG, q1]
  · beta_reduce
    rw [dite_eq_left (corner_mem hv)]; exact G1
end simplices

section cochain
/-- The rule of the statement: on each edge `[u,v]` and for each continuous real `L` on this edge with
`f = L + ℤ` we have `a[u,v] = (L(v) - L(u)) - (g(v) - g(u))`. -/
def Describes (f : C(space K, S1)) (g : Vertex K → ℝ) (a : (chains ℤ K).Co 1) : Prop :=
  ∀ (u v : Vertex K) (h : [u.val, v.val].toFinset ∈ K.faces) (L : space K → ℝ),
    IsLift f [u.val, v.val].toFinset L →
    (a (sx ℤ [u.val, v.val] rfl h) : ℝ) = (L (corner v) - L (corner u)) - (g v - g u)

/-- `g` consists of real numbers with `f(v) = g(v) + ℤ`. -/
def Chosen (f : C(space K, S1)) (g : Vertex K → ℝ) : Prop := ∀ v, (g v : S1) = f (corner v)

variable {f f' : C(space K, S1)} {g g' : Vertex K → ℝ} {a a' : (chains ℤ K).Co 1}

lemma exists_chosen (f : C(space K, S1)) : ∃ g, Chosen f g := by
  choose g hg using fun v : Vertex K => QuotientAddGroup.mk_surjective (f (corner v))
  exact ⟨g, hg⟩

/-- It is enough to know the rule for one lift on each edge. -/
lemma describes_of (h : ∀ (u v : Vertex K) (h : [u.val, v.val].toFinset ∈ K.faces), ∃ L,
    IsLift f [u.val, v.val].toFinset L ∧
    (a (sx ℤ [u.val, v.val] rfl h) : ℝ) = (L (corner v) - L (corner u)) - (g v - g u)) :
    Describes f g a := by
  intro u v hK L hL
  obtain ⟨L', hL', e⟩ := h u v hK
  have := constant hK hL hL' (corner_mem (v := u) (by simp)) (corner_mem (v := v) (by simp))
  rw [e]; linarith

/-- The two vertices of an edge. -/
lemma ends {l : List V} (hK : l.toFinset ∈ K.faces) {x : V} (hx : x ∈ l) :
    ({x} : Finset V) ∈ K.faces :=
  K.down hK (singleton_subset_iff.mpr (List.mem_toFinset.mpr hx))

/-- There is only one such `a`. -/
lemma describes_unique (hg : Chosen f g) (h : Describes f g a) (h' : Describes f g a') : a = a' := by
  refine C_ext fun l hl hK _ => ?_
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  let u : Vertex K := ⟨x, ends hK (by simp)⟩
  let v : Vertex K := ⟨y, ends hK (by simp)⟩
  obtain ⟨L, hL, _⟩ := lift f hK u (by simp [u]) (g u) (hg u)
  have := (h u v hK L hL).trans (h' u v hK L hL).symm
  exact_mod_cast this

/-- The numbers `a[u,v]` are integers, so there is such an `a`. -/
lemma describes_exists (hg : Chosen f g) : ∃ a, Describes f g a := by
  classical
  have ex : ∀ u v : Vertex K, ∃ n : ℤ, ∀ (_ : [u.val, v.val].toFinset ∈ K.faces) (L : space K → ℝ),
      IsLift f [u.val, v.val].toFinset L →
      (n : ℝ) = (L (corner v) - L (corner u)) - (g v - g u) := by
    intro u v
    by_cases hK : [u.val, v.val].toFinset ∈ K.faces
    · obtain ⟨L, hL, _⟩ := lift f hK u (by simp) (g u) (hg u)
      obtain ⟨n, hn⟩ := sameClass.mp ((hL.2 _ (corner_mem (v := v) (by simp))).trans (hg v).symm)
      obtain ⟨m, hm⟩ := sameClass.mp ((hL.2 _ (corner_mem (v := u) (by simp))).trans (hg u).symm)
      refine ⟨n - m, fun _ L' hL' => ?_⟩
      have := constant hK hL hL' (corner_mem (v := u) (by simp)) (corner_mem (v := v) (by simp))
      push_cast
      rw [← hn, ← hm]; linarith
    · exact ⟨0, fun h => (hK h).elim⟩
  choose n hn using ex
  let a : (chains ℤ K).Co 1 := values (ofOrder K) 1 fun l => match l with
    | [x, y] => if h : ({x} : Finset V) ∈ K.faces ∧ ({y} : Finset V) ∈ K.faces then
        n ⟨x, h.1⟩ ⟨y, h.2⟩ else 0
    | _ => 0
  have up : ∀ (u v : Vertex K) (h : [u.val, v.val].toFinset ∈ K.faces), u.val < v.val →
      a (sx ℤ [u.val, v.val] rfl h) = n u v := fun u v h l => by
    refine (values_sx (ofOrder K) _ [u.val, v.val] rfl h (by simpa [ofOrder] using l)).trans ?_
    exact dite_eq_left ⟨u.property, v.property⟩
  refine ⟨a, fun u v h L hL => ?_⟩
  rcases lt_trichotomy u.val v.val with l | l | l
  · rw [up u v h l]; exact hn u v h L hL
  · obtain rfl : u = v := Subtype.ext l
    have z : sx ℤ [u.val, u.val] rfl h = 0 := Subtype.ext (word_zero ℤ (by simp))
    rw [z, map_zero]; simp
  · have sw : [u.val, v.val].toFinset = [v.val, u.val].toFinset := by simp [pair_comm]
    have h' : [v.val, u.val].toFinset ∈ K.faces := sw ▸ h
    have z : sx ℤ [u.val, v.val] rfl h = -sx ℤ [v.val, u.val] rfl h' := Subtype.ext
      (ReducedChains.turn u.val v.val)
    rw [z, map_neg, up v u h' l]
    push_cast
    rw [hn v u h' L (sw ▸ hL)]
    ring

/-- Step 1. `a` is a cocycle: on a triangle `f` has one lift, and its differences add up. -/
lemma describes_cocycle (hg : Chosen f g) (h : Describes f g a) : a ∈ (chains ℤ K).ZC 1 := by
  refine LinearMap.mem_ker.mpr (C_ext fun l hl hK _ => ?_)
  obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hl
  let u : Vertex K := ⟨x, ends hK (by simp)⟩
  let v : Vertex K := ⟨y, ends hK (by simp)⟩
  let w : Vertex K := ⟨z, ends hK (by simp)⟩
  obtain ⟨L, hL, _⟩ := lift f hK u (by simp [u]) (g u) (hg u)
  have e : ∀ (p q : Vertex K) (hs : [p.val, q.val].toFinset ⊆ [x, y, z].toFinset),
      (a (sx ℤ [p.val, q.val] rfl (K.down hK hs)) : ℝ) =
        (L (corner q) - L (corner p)) - (g q - g p) :=
    fun p q hs => h p q _ L (hL.mono hs)
  have e₁ := e v w (by intro t; simp [v, w]; tauto)
  have e₂ := e u w (by intro t; simp [u, w]; tauto)
  have e₃ := e u v (by intro t; simp [u, v]; tauto)
  change a ((chains ℤ K).bd 1 (sx ℤ [x, y, z] _ hK)) = 0
  rw [bd_triangle, map_add, map_sub]
  have : ((a (sx ℤ [y, z] rfl (sub_face (by simp) hK)) - a (sx ℤ [x, z] rfl (sub_face (by simp) hK)) +
      a (sx ℤ [x, y] rfl (sub_face (by simp) hK)) : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination e₁ - e₂ + e₃
  exact_mod_cast this

/-- A function on the vertices as a cochain. -/
def onVertices (n : Vertex K → ℤ) : (chains ℤ K).Co 0 := by
  classical
  exact values (ofOrder K) 0 fun l => match l with
    | [x] => if h : ({x} : Finset V) ∈ K.faces then n ⟨x, h⟩ else 0
    | _ => 0
lemma onVertices_sx (n : Vertex K → ℤ) (x : V) (h : [x].toFinset ∈ K.faces) :
    onVertices n (sx ℤ [x] rfl h) = n ⟨x, by simpa using h⟩ := by
  classical
  refine (values_sx (ofOrder K) _ [x] rfl h (by simp)).trans ?_
  exact dite_eq_left (by simpa using h)

lemma δ_edge (n : (chains ℤ K).Co 0) (x y : V) (h : [x, y].toFinset ∈ K.faces) :
    (chains ℤ K).δ 0 n (sx ℤ [x, y] rfl h) = n (sx ℤ [y] rfl (sub_face (by simp) h)) -
      n (sx ℤ [x] rfl (sub_face (by simp) h)) := by
  rw [Cx.δ_apply, bd_edge, map_sub]

/-- Step 1. Another choice of `g` changes it by a function `V → ℤ`, and `a` by its coboundary. -/
lemma change_g (hg : Chosen f g) (hg' : Chosen f g') (h : Describes f g a)
    (h' : Describes f g' a') : a - a' ∈ (chains ℤ K).BC 1 := by
  choose n hn using fun v => sameClass.mp ((hg' v).trans (hg v).symm)
  refine Cx.mem_BC.mpr ⟨onVertices n, C_ext fun l hl hK _ => ?_⟩
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hl
  let u : Vertex K := ⟨x, ends hK (by simp)⟩
  let v : Vertex K := ⟨y, ends hK (by simp)⟩
  obtain ⟨L, hL, _⟩ := lift f hK u (by simp [u]) (g u) (hg u)
  have e₁ := h u v hK L hL
  have e₂ := h' u v hK L hL
  rw [δ_edge, onVertices_sx, onVertices_sx, LinearMap.sub_apply]
  have : ((n v - n u : ℤ) : ℝ) =
      ((a (sx ℤ [x, y] rfl hK) - a' (sx ℤ [x, y] rfl hK) : ℤ) : ℝ) := by
    push_cast
    rw [← hn, ← hn]
    linear_combination e₂ - e₁
  exact_mod_cast this

/-- Step 1. For `f + f'` one can choose `g + g'`, and sums go to sums. -/
lemma describes_add (hg : Chosen f g) (hg' : Chosen f' g') (h : Describes f g a)
    (h' : Describes f' g' a') : Chosen (f + f') (g + g') ∧ Describes (f + f') (g + g') (a + a') := by
  refine ⟨fun v => ?_, describes_of fun u v hK => ?_⟩
  · change ((g v + g' v : ℝ) : S1) = f (corner v) + f' (corner v)
    rw [AddCircle.coe_add, hg, hg']
  · obtain ⟨L, hL, _⟩ := lift f hK u (by simp) (g u) (hg u)
    obtain ⟨L', hL', _⟩ := lift f' hK u (by simp) (g' u) (hg' u)
    refine ⟨L + L', ⟨hL.1.add hL'.1, fun x hx => ?_⟩, ?_⟩
    · change ((L x + L' x : ℝ) : S1) = f x + f' x
      rw [AddCircle.coe_add, hL.2 x hx, hL'.2 x hx]
    · rw [LinearMap.add_apply]
      push_cast
      rw [h u v hK L hL, h' u v hK L' hL']
      simp only [Pi.add_apply]
      ring
end cochain
end Arche.Lessons.SimplicialCohomology.CircleMaps
