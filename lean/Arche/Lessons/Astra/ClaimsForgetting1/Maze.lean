import Mathlib

namespace Arche.Lessons.Astra.ClaimsForgetting1.Maze
open Finset
noncomputable section
open scoped Classical

/-- Edges have names, so loops and parallel walls survive contraction of the
outer boundary. The ordering of the ends is for taking differences only. -/
structure Net (E V : Type) where
  a : E → V
  b : E → V

namespace Net
variable {E V : Type} (G : Net E V) (S : Set E)

inductive Reach : V → V → Prop where
  | refl (x) : Reach x x
  | edge (e) : e ∈ S → Reach (G.a e) (G.b e)
  | symm {x y} : Reach x y → Reach y x
  | trans {x y z} : Reach x y → Reach y z → Reach x z

def Connected := ∀ x y, G.Reach S x y

/-- A ring is an edge together with a return route avoiding it. A shortest
such route is simple. A loop uses the empty return route. -/
def Ring := ∃ e ∈ S, G.Reach (S \ {e}) (G.a e) (G.b e)
def Tree := G.Connected S ∧ ¬ G.Ring S

def diff (u : V → ℚ) (e : E) := u (G.b e) - u (G.a e)

lemma constant (u : V → ℚ) (h : ∀ e ∈ S, G.diff u e = 0)
    {x y} (r : G.Reach S x y) : u x = u y := by
  induction r with
  | refl => rfl
  | edge e he => exact (sub_eq_zero.mp (h e he)).symm
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

def colour (x : V) (y : V) : ℚ := if G.Reach S x y then 0 else 1

lemma same (x : V) (e : E) (he : e ∈ S) : G.diff (G.colour S x) e = 0 := by
  have eq : G.Reach S x (G.b e) ↔ G.Reach S x (G.a e) :=
    ⟨fun h => h.trans (.symm (.edge e he)),fun h => h.trans (.edge e he)⟩
  simp [diff,colour,eq]

lemma cut (h : ¬ G.Ring S) (e : E) (he : e ∈ S) :
    ∃ u : V → ℚ, ∀ i ∈ S, G.diff u i = if i = e then 1 else 0 := by
  have nr : ¬ G.Reach (S \ {e}) (G.a e) (G.b e) := fun r => h ⟨e,he,r⟩
  refine ⟨G.colour (S \ {e}) (G.a e),fun i hi => ?_⟩
  split
  · subst i; simp [diff,colour,nr,Reach.refl]
  · rename_i ne; exact G.same _ _ _ ⟨hi,ne⟩

variable [Fintype E]

def pair (z : E → ℚ) (u : V → ℚ) := ∑ e, z e * G.diff u e

lemma walk {x y} (h : G.Reach S x y) :
    ∃ z : E → ℚ, (∀ e ∉ S, z e = 0) ∧ ∀ u, G.pair z u = u y - u x := by
  induction h with
  | refl => exact ⟨0,fun _ _ => rfl,by simp [pair]⟩
  | edge e he =>
    refine ⟨fun i => if i = e then 1 else 0,fun i hi => ?_,?_⟩
    · exact ite_eq_right (by rintro rfl; contradiction)
    · simp [pair,ite_mul,diff]
  | symm _ ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨-z,fun e he => by simp [hz e he],fun u => ?_⟩
    simpa [pair] using congrArg Neg.neg (h u)
  | trans _ _ i j =>
    obtain ⟨z,hz,h⟩ := i
    obtain ⟨w,hw,k⟩ := j
    refine ⟨z+w,fun e he => by simp [hz e he,hw e he],fun u => ?_⟩
    simp only [pair,Pi.add_apply,add_mul,sum_add_distrib] at *
    rw [h,k]; ring

lemma ring_iff : G.Ring S ↔ ∃ z : E → ℚ, z ≠ 0 ∧ (∀ e ∉ S, z e = 0) ∧
    ∀ u, G.pair z u = 0 := by
  constructor
  · rintro ⟨e,he,r⟩
    obtain ⟨z,hz,h⟩ := G.walk _ r
    have ze : z e = 0 := hz _ (by simp)
    refine ⟨fun i => z i - if i = e then 1 else 0,?_,?_,?_⟩
    · intro eq; simpa [ze] using congrFun eq e
    · intro i hi
      dsimp only
      rw [hz i (fun k => hi k.1),ite_eq_right (by rintro rfl; contradiction),sub_zero]
    · intro u
      unfold pair at *
      simp [sub_mul,sum_sub_distrib,h,ite_mul]; rfl
  · rintro ⟨z,nz,hz,h⟩; by_contra nr
    apply nz
    funext e
    by_cases he : e ∈ S
    · obtain ⟨u,hu⟩ := G.cut S nr e he
      have eq : G.pair z u = ∑ i, z i * (if i = e then 1 else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · rw [hu i hi]
        simp [hz i hi]
      rw [h] at eq
      simpa [mul_ite] using eq.symm
    exact hz e he

/-- The vertex colours are determined by the value at a root and the edge
differences precisely for connected nets. Arbitrary differences can be realized
precisely on forests. -/
def paint (o : V) : (V → ℚ) →ₗ[ℚ] ((S → ℚ) × ℚ) where
  toFun u := (fun e => G.diff u e.val,u o)
  map_add' u v := by ext <;> simp [diff] <;> ring
  map_smul' c u := by ext <;> simp [diff] <;> ring

omit [Fintype E] in
lemma inj (o : V) : Function.Injective (G.paint S o) ↔ G.Connected S := by
  constructor
  · intro h x y
    have eq : G.colour S x = fun _ => G.colour S x o := by
      apply h
      apply Prod.ext _ rfl
      funext i
      exact (G.same S x i i.property).trans (sub_self _).symm
    have e := (congrFun eq x).trans (congrFun eq y).symm
    simpa [colour,Reach.refl] using e.symm
  · intro h u v e
    funext y
    have d : ∀ i ∈ S, G.diff (u-v) i = 0 := by
      intro i hi
      have l : G.diff u i = G.diff v i := congrFun (congrArg Prod.fst e) ⟨i,hi⟩
      simp only [diff,Pi.sub_apply] at *
      linarith
    have r := G.constant S _ d (h y o)
    exact sub_eq_zero.mp (r.trans (sub_eq_zero.mpr (congrArg Prod.snd e)))

lemma surj (o : V) : Function.Surjective (G.paint S o) ↔ ¬ G.Ring S := by
  constructor
  · rintro h ⟨e,he,r⟩
    obtain ⟨u,hu⟩ := h (fun i => if i.val = e then 1 else 0,0)
    have d (i : E) (hi : i ∈ S) : G.diff u i = if i = e then 1 else 0 :=
      congrFun (congrArg Prod.fst hu) ⟨i,hi⟩
    have a := G.constant _ u (fun i hi => (d i hi.1).trans (ite_eq_right hi.2)) r
    have b := d e he
    simp [diff,a] at b
  · intro h
    choose u hu using fun i : S => G.cut S h i.val i.property
    rintro ⟨v,q⟩
    let f := fun x => ∑ i : S, v i * u i x
    refine ⟨fun x => f x + (q - f o),Prod.ext ?_ (by change f o + _ = _; dsimp; ring)⟩
    funext e
    change f (G.b e) + _ - (f (G.a e) + _) = v e
    rw [add_sub_add_right_eq_sub]
    unfold f
    rw [← sum_sub_distrib]
    apply Eq.trans (b := ∑ i : S, v i * if e.val = i.val then 1 else 0)
    · apply sum_congr rfl
      intro i _
      rw [← mul_sub,← hu i e e.property]; rfl
    simp [mul_ite,Subtype.val_inj]

lemma count [Fintype V] (o : V) :
    G.Tree S ↔ G.Connected S ∧ Fintype.card V = Fintype.card S + 1 := by
  rw [Tree,← G.inj S o,← G.surj S o]
  refine and_congr_right (fun h => ?_)
  constructor
  · intro hs
    simpa using (LinearEquiv.ofBijective _ ⟨h,hs⟩).finrank_eq
  · intro he
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using he)).mp h

lemma count' [Fintype V] (o : V) :
    G.Tree S ↔ ¬ G.Ring S ∧ Fintype.card V = Fintype.card S + 1 := by
  rw [Tree,and_comm,← G.inj S o,← G.surj S o]
  refine and_congr_right (fun h => ?_)
  constructor
  · intro hi
    simpa using (LinearEquiv.ofBijective _ ⟨hi,h⟩).finrank_eq
  · intro he
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simpa using he)).mpr h

end Net
