import Arche.Lessons.SimplicialCohomology.Cup
import Arche.Lessons.SimplicialCohomology.Universal
import Arche.Lessons.Simplicial.MayerVietoris
import Arche.Lessons.Simplicial.Cone

/-! Products of classes of degree one on the torus with seven vertices and on the bouquet of a
sphere and two circles. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.TorusProducts
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared CupFormula Cup

/-- The torus with the vertices `ℤ/7` and the triangles `{i,i+1,i+3}` and `{i,i+2,i+3}`. -/
def torus : Complex (Fin 7) where
  faces := {s | ∃ i : Fin 7, s ⊆ {i, i+1, i+3} ∨ s ⊆ {i, i+2, i+3}}
  empty := ⟨0, .inl (Finset.empty_subset _)⟩
  down := fun ⟨i, h⟩ g => ⟨i, h.imp g.trans g.trans⟩

/-- Every edge goes from `i` to `i+1`, `i+2` or `i+3`. -/
def step (a b : Fin 7) : Prop := b = a+1 ∨ b = a+2 ∨ b = a+3
instance : DecidableRel step := fun a b => by unfold step; infer_instance

lemma step_trans : ∀ i a b c : Fin 7, step a b → step b c →
    (a = i ∨ a = i+1 ∨ a = i+3) ∧ (b = i ∨ b = i+1 ∨ b = i+3) ∧ (c = i ∨ c = i+1 ∨ c = i+3) ∨
    (a = i ∨ a = i+2 ∨ a = i+3) ∧ (b = i ∨ b = i+2 ∨ b = i+3) ∧ (c = i ∨ c = i+2 ∨ c = i+3) →
    (b = a+1 ∨ b = a+2) ∧ c = a+3 := by decide +kernel

lemma triangle {s : Finset (Fin 7)} (hs : s ∈ torus.faces) {a b c : Fin 7} (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (h : step a b) (g : step b c) :
    (b = a+1 ∨ b = a+2) ∧ c = a+3 := by
  obtain ⟨i, hi | hi⟩ := hs
  · exact step_trans i a b c h g (.inl ⟨by simpa using hi ha, by simpa using hi hb,
      by simpa using hi hc⟩)
  · exact step_trans i a b c h g (.inr ⟨by simpa using hi ha, by simpa using hi hb,
      by simpa using hi hc⟩)

/-- The directions of the idea of the proof. They do not come from an order of all vertices. -/
def cyclic : Directions torus where
  lt := step
  asymm := fun _ _ a _ b _ => (by decide : ∀ a b : Fin 7, step a b → ¬ step b a) a b
  trans := fun _ hs _ ha _ hb _ hc h g => .inr (.inr (triangle hs ha hb hc h g).2)
  total := fun _ _ a _ b _ => (by decide : ∀ a b : Fin 7, a ≠ b → step a b ∨ step b a) a b

@[simp] lemma cyclic_lt (a b : Fin 7) : cyclic.lt a b ↔ step a b := Iff.rfl

lemma kinds : ∀ i : Fin 7, i+1-i = 1 ∧ i+2-i = 2 ∧ i+3-i = 3 ∧ i+3-(i+1) = 2 ∧ i+3-(i+2) = 1 ∧
    step i (i+1) ∧ step i (i+2) ∧ step i (i+3) ∧ step (i+1) (i+3) ∧ step (i+2) (i+3) := by decide

variable (R : Type) [CommRing R]

/-- The cochain with the value `u k` on all edges from `i` to `i+k`. -/
def constant (u : Fin 7 → R) : (chains R torus).Co 1 :=
  values cyclic 1 fun l => match l with
    | [a, b] => u (b - a)
    | _ => 0

variable {R}
lemma constant_edge (u : Fin 7 → R) (a b : Fin 7) (hK : [a, b].toFinset ∈ torus.faces)
    (h : step a b) : constant R u (sx R [a, b] rfl hK) = u (b - a) :=
  values_sx cyclic _ [a, b] rfl hK (by simpa using h)

/-- A cochain that depends only on the kind of the edge is a cocycle if the values for `+1` and
`+2` add up to the one for `+3`. -/
lemma constant_cocycle (u : Fin 7 → R) (h : u 1 + u 2 = u 3) :
    constant R u ∈ (chains R torus).ZC 1 := by
  refine LinearMap.mem_ker.mpr (cyclic.ext fun l hl hK hs => ?_)
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
  have hs' : (step a b ∧ step a c) ∧ step b c := by simpa using hs
  obtain ⟨⟨ab, ac⟩, bc⟩ := hs'
  change constant R u ((chains R torus).bd 1 _) = 0
  rw [bd_triangle, map_add, map_sub, constant_edge u _ _ _ bc, constant_edge u _ _ _ ac,
    constant_edge u _ _ _ ab]
  obtain ⟨e | e, rfl⟩ := triangle hK (a := a) (b := b) (c := c) (by simp) (by simp) (by simp) ab bc
  · subst e
    obtain ⟨k1, _, k3, k4, _⟩ := kinds a
    rw [k1, k3, k4, ← h]; ring
  · subst e
    obtain ⟨_, k2, k3, _, k5, _⟩ := kinds a
    rw [k2, k3, k5, ← h]; ring

lemma first_face (i : Fin 7) : [i, i+1, i+3].toFinset ∈ torus.faces := ⟨i, .inl (by simp)⟩
lemma second_face (i : Fin 7) : [i, i+2, i+3].toFinset ∈ torus.faces := ⟨i, .inr (by simp)⟩

variable (R) in
/-- The chain `z = ∑ [i,i+1,i+3] - ∑ [i,i+2,i+3]`. -/
def z : (chains R torus).X 2 :=
  ∑ i, sx R [i, i+1, i+3] rfl (first_face i) - ∑ i, sx R [i, i+2, i+3] rfl (second_face i)

/-- The edges of each kind cancel. -/
lemma z_cycle : (chains R torus).bd 1 (z R) = 0 := by
  apply Subtype.ext
  rw [z, map_sub, map_sum, map_sum]
  simp only [bd_triangle]
  change (∑ i, _ : (chains R torus).X 1).val - (∑ i, _ : (chains R torus).X 1).val = 0
  rw [sum_val, sum_val]
  change ∑ i : Fin 7, (word R [i+1, i+3] - word R [i, i+3] + word R [i, i+1]) -
    ∑ i : Fin 7, (word R [i+2, i+3] - word R [i, i+3] + word R [i, i+2]) = 0
  have s1 : ∑ i : Fin 7, word R [i+1, i+3] = ∑ i : Fin 7, word R [i, i+2] := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) fun i => word R [i, i+2]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.coe_addRight, show i+1+2 = i+3 by revert i; decide]
  have s2 : ∑ i : Fin 7, word R [i+2, i+3] = ∑ i : Fin 7, word R [i, i+1] := by
    rw [← Equiv.sum_comp (Equiv.addRight (2 : Fin 7)) fun i => word R [i, i+1]]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Equiv.coe_addRight, show i+2+1 = i+3 by revert i; decide]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, s1, s2]
  abel

/-- The cocycle with the values 1, 0, 1. -/
def f (R : Type) [CommRing R] : (chains R torus).ZC 1 :=
  ⟨constant R ![0, 1, 0, 1, 0, 0, 0], constant_cocycle _ (by simp)⟩
/-- The cocycle with the values 0, 1, 1. -/
def g (R : Type) [CommRing R] : (chains R torus).ZC 1 :=
  ⟨constant R ![0, 0, 1, 1, 0, 0, 0], constant_cocycle _ (by simp)⟩

/-- `f ∪ g` is 1 on the first kind of triangles and 0 on the second kind, so its value on `z`
is 7. -/
lemma cup_z : cup cyclic (show 1 + 1 = 2 from rfl) (f R).val (g R).val (z R) = 7 := by
  have one : ∀ i : Fin 7, cup cyclic (show 1 + 1 = 2 from rfl) (f R).val (g R).val
      (sx R [i, i+1, i+3] rfl (first_face i)) = 1 := by
    intro i
    obtain ⟨k1, _, _, k4, _, h1, _, h3, h4, _⟩ := kinds i
    rw [cup_triangle cyclic _ _ _ _ _ (first_face i) (by simp [h1, h3, h4]), f, g,
      constant_edge _ _ _ _ h1, constant_edge _ _ _ _ h4, k1, k4]
    simp
  have two : ∀ i : Fin 7, cup cyclic (show 1 + 1 = 2 from rfl) (f R).val (g R).val
      (sx R [i, i+2, i+3] rfl (second_face i)) = 0 := by
    intro i
    obtain ⟨_, k2, _, _, k5, _, h2, h3, _, h5⟩ := kinds i
    rw [cup_triangle cyclic _ _ _ _ _ (second_face i) (by simp [h2, h3, h5]), f, g,
      constant_edge _ _ _ _ h2, constant_edge _ _ _ _ h5, k2, k5]
    simp
  rw [z, map_sub, map_sum, map_sum, Finset.sum_congr rfl fun i _ => one i,
    Finset.sum_congr rfl fun i _ => two i]
  simp

/-- Step 2. The product of the two classes is not 0, if `7 ≠ 0` in `R`. -/
theorem product_torus (h7 : (7 : R) ≠ 0) (o : Directions torus) :
    prod o (show 1 + 1 = 2 from rfl) (Cx.ccl (f R)) (Cx.ccl (g R)) ≠ 0 := by
  rw [independent o cyclic, prod_ccl]
  intro h
  obtain ⟨u, hu⟩ := (Cx.ccl_zero _).mp h
  apply h7
  rw [← cup_z, ← show (chains R torus).δ 1 u = cup cyclic _ (f R).val (g R).val from hu,
    Cx.δ_apply, z_cycle, map_zero]

section bouquet
/-- The border of the tetrahedron `{0,1,2,3}`. -/
def sphere : Complex (Fin 8) := Cone.shell {0, 1, 2, 3} (by simp)
/-- The borders of the triangles `{0,4,5}` and `{0,6,7}`. -/
def circle₁ : Complex (Fin 8) := Cone.shell {0, 4, 5} (by simp)
def circle₂ : Complex (Fin 8) := Cone.shell {0, 6, 7} (by simp)
/-- The union `W` of the border of a tetrahedron and the borders of two triangles, with exactly
the vertex 0 in common. -/
def bouquet : Complex (Fin 8) :=
  MayerVietoris.union (MayerVietoris.union sphere circle₁) circle₂

lemma bouquet_faces (s : Finset (Fin 8)) : s ∈ bouquet.faces ↔
    (s ⊂ {0, 1, 2, 3} ∨ s ⊂ {0, 4, 5}) ∨ s ⊂ {0, 6, 7} := Iff.rfl

/-- All triangles of `W` lie in the border of the tetrahedron. -/
lemma big_face {s : Finset (Fin 8)} (hs : s ∈ bouquet.faces) (h : 3 ≤ s.card) :
    s ⊂ {0, 1, 2, 3} := by
  rcases hs with (hs | hs) | hs
  · exact hs
  · have := Finset.card_lt_card (show s ⊂ {0, 4, 5} from hs)
    have : ({0, 4, 5} : Finset (Fin 8)).card = 3 := rfl
    omega
  · have := Finset.card_lt_card (show s ⊂ {0, 6, 7} from hs)
    have : ({0, 6, 7} : Finset (Fin 8)).card = 3 := rfl
    omega

lemma sphere_in : IsMap sphere bouquet id := fun s hs => by
  rw [Finset.image_id]; exact .inl (.inl hs)

/-- Over a field a cocycle of degree 1 on the border of the tetrahedron is a coboundary. -/
lemma sphere_exact (R : Type) [Field R] (f : (chains R sphere).ZC 1) :
    ∃ u, (chains R sphere).δ 0 u = f.val := by
  have none : Subsingleton (H R sphere false 2) := by
    have : Subsingleton (H R sphere true 2) :=
      Cone.offTop R (k := 2) ({0, 1, 2, 3} : Finset (Fin 8)) (by simp) (by decide)
    refine Cone.trivialH R fun x => ?_
    have h := (Boundary.zeroClass (⟨x.val, x.property.1, by
      have := x.property.2; simpa [diff] using this⟩ : Z R sphere true 2)).mp (Subsingleton.elim _ _)
    simpa [B, diff] using h
  exact (Cx.ccl_zero f).mp (Universal.trivial_cohomology R sphere 1 none _)

/-- Step 3. Each class has a representative that is 0 on the edges of the tetrahedron. -/
lemma representative (R : Type) [Field R] (x : (chains R bouquet).HC 1) :
    ∃ f : (chains R bouquet).ZC 1, Cx.ccl f = x ∧
      ∀ (a b : Fin 8) (hK : [a, b].toFinset ∈ bouquet.faces), [a, b].toFinset ∈ sphere.faces →
        f.val (sx R [a, b] rfl hK) = 0 := by
  classical
  obtain ⟨f, rfl⟩ := Cx.ccl_onto x
  obtain ⟨u, hu⟩ := sphere_exact R ⟨_, (pushHom sphere_in).pull_cocycle f.property⟩
  have v0 : [(0 : Fin 8)].toFinset ∈ sphere.faces := by
    change ([(0 : Fin 8)].toFinset) ⊂ {0, 1, 2, 3}; decide
  -- `u`, extended by its value at the common vertex
  let w : (chains R bouquet).Co 0 := values (ofOrder bouquet) 0 fun l =>
    if h : l.length = 0+1 ∧ l.toFinset ∈ sphere.faces then u (sx R l h.1 h.2)
    else u (sx R [0] rfl v0)
  have hw : ∀ (a : Fin 8) (hK : [a].toFinset ∈ bouquet.faces) (ha : [a].toFinset ∈ sphere.faces),
      w (sx R [a] rfl hK) = u (sx R [a] rfl ha) := by
    intro a hK ha
    rw [values_sx _ _ _ _ _ (by simp)]
    exact dite_eq_left ⟨rfl, ha⟩
  have cl : f.val - (chains R bouquet).δ 0 w ∈ (chains R bouquet).ZC 1 :=
    Submodule.sub_mem _ f.property (Cx.mem_ZC.mpr fun x => by
      rw [Cx.δ_apply, (chains R bouquet).sq, map_zero])
  refine ⟨⟨_, cl⟩, (Cx.ccl_eq _ _).mpr ⟨-w, ?_⟩, fun a b hK ha => ?_⟩
  · ext x
    change -(w ((chains R bouquet).bd 0 x)) = f.val x - w ((chains R bouquet).bd 0 x) - f.val x
    ring
  · have e := LinearMap.congr_fun hu (sx R [a, b] rfl ha)
    rw [Cx.δ_apply, bd_edge, map_sub] at e
    have i : (pushHom sphere_in).f 1 (sx R [a, b] rfl ha) = sx R [a, b] rfl hK :=
      Subtype.ext (Boundary.onWord R id [a, b])
    change f.val _ - w ((chains R bouquet).bd 0 _) = 0
    rw [bd_edge, map_sub, hw b _ (sub_face (by simp) ha), hw a _ (sub_face (by simp) ha), e]
    change f.val _ - f.val ((pushHom sphere_in).f 1 _) = 0
    rw [i, sub_self]

/-- Step 3. All products of two classes of degree 1 vanish on `W`. -/
theorem product_bouquet (R : Type) [Field R] (o : Directions bouquet)
    (x y : (chains R bouquet).HC 1) : prod o (show 1 + 1 = 2 from rfl) x y = 0 := by
  obtain ⟨f, rfl, hf⟩ := representative R x
  obtain ⟨g, rfl, _⟩ := representative R y
  rw [prod_ccl]
  apply (Cx.ccl_zero _).mpr
  have : cup o (show 1 + 1 = 2 from rfl) f.val g.val = 0 := by
    refine o.ext fun l hl hK hs => ?_
    have big := big_face hK (by rw [List.toFinset_card_of_nodup (o.nodup hK hs), hl])
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
    rw [cup_triangle o _ _ _ _ _ hK hs, hf a b _ (sphere.down big (by
      intro x; simp only [List.mem_toFinset, List.mem_cons]; tauto)), zero_mul]
    rfl
  change cup o (show 1 + 1 = 2 from rfl) f.val g.val ∈ (chains R bouquet).BC 2
  rw [this]; exact Submodule.zero_mem _
end bouquet
end Arche.Lessons.SimplicialCohomology.TorusProducts
