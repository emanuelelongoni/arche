import Arche.Lessons.SimplicialCohomology.Cup

/-! On the projective plane with six vertices a class of degree one modulo two has a square that is
not zero. -/
noncomputable section
namespace Arche.Lessons.SimplicialCohomology.FalseSquare
open Arche.Lessons.Simplicial Arche.Lessons.Simplicial.Chains Shared CupFormula Cup

/-- The projective plane with the vertices `0,1,2,3,4` and `c = 5`, and the triangles
`{c,i,i+1}` and `{i,i+1,i+3}` with `i` modulo 5. -/
def plane : Complex (Fin 6) where
  faces := {s | ∃ i : Fin 5, s ⊆ {5, i.castSucc, (i+1).castSucc} ∨
    s ⊆ {i.castSucc, (i+1).castSucc, (i+3).castSucc}}
  empty := ⟨0, .inl (Finset.empty_subset _)⟩
  down := fun ⟨i, h⟩ g => ⟨i, h.imp g.trans g.trans⟩

instance (s : Finset (Fin 6)) : Decidable (s ∈ plane.faces) :=
  inferInstanceAs (Decidable (∃ i : Fin 5, s ⊆ {5, i.castSucc, (i+1).castSucc} ∨
    s ⊆ {i.castSucc, (i+1).castSucc, (i+3).castSucc}))

/-- The function that is 1 on the edges `01, 13, 34, 4c, 0c` and 0 on all others. -/
def five (a b : Fin 6) : ZMod 2 :=
  if (a, b) ∈ ([(0,1), (1,3), (3,4), (4,5), (0,5)] : List (Fin 6 × Fin 6)) then 1 else 0

@[simp] lemma order_lt (a b : Fin 6) : (ofOrder plane).lt a b ↔ a < b := Iff.rfl

/-- The cochain with these values. -/
def f : (chains (ZMod 2) plane).Co 1 :=
  values (ofOrder plane) 1 fun l => match l with
    | [a, b] => five a b
    | _ => 0

lemma f_edge (a b : Fin 6) (hK : [a, b].toFinset ∈ plane.faces) (h : a < b) :
    f (sx (ZMod 2) [a, b] rfl hK) = five a b :=
  values_sx (ofOrder plane) _ [a, b] rfl hK (by simpa using h)

/-- Each triangle contains 0 or 2 of the five edges. -/
lemma even : ∀ a b c : Fin 6, a < b → b < c → [a, b, c].toFinset ∈ plane.faces →
    five b c - five a c + five a b = 0 := by decide +kernel

lemma f_cocycle : f ∈ (chains (ZMod 2) plane).ZC 1 := by
  refine LinearMap.mem_ker.mpr ((ofOrder plane).ext fun l hl hK hs => ?_)
  obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.mp hl
  have hs' : (a < b ∧ a < c) ∧ b < c := by simpa using hs
  obtain ⟨⟨ab, ac⟩, bc⟩ := hs'
  change f ((chains (ZMod 2) plane).bd 1 _) = 0
  rw [bd_triangle, map_add, map_sub, f_edge _ _ _ bc, f_edge _ _ _ ac, f_edge _ _ _ ab]
  exact even a b c ab bc hK

/-- The ten triangles. -/
def tri : Fin 10 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,5), (1,2,5), (2,3,5), (3,4,5), (0,4,5), (0,1,3), (1,2,4), (0,2,3), (1,3,4), (0,2,4)]

lemma tri_face : ∀ j, [(tri j).1, (tri j).2.1, (tri j).2.2].toFinset ∈ plane.faces := by
  decide +kernel
lemma tri_lt : ∀ j, (tri j).1 < (tri j).2.1 ∧ (tri j).2.1 < (tri j).2.2 := by decide

/-- Every triangle occurs once. -/
lemma tri_all : ∀ a b c : Fin 6, a < b → b < c → [a, b, c].toFinset ∈ plane.faces →
    (Finset.univ.filter fun j => tri j = (a, b, c)).card = 1 := by decide +kernel

/-- The sum of all triangles. -/
def whole : (chains (ZMod 2) plane).X 2 :=
  ∑ j, sx (ZMod 2) [(tri j).1, (tri j).2.1, (tri j).2.2] rfl (tri_face j)

/-- Each edge lies in two triangles. -/
lemma whole_cycle : (chains (ZMod 2) plane).bd 1 whole = 0 := by
  apply Subtype.ext
  rw [whole, map_sum]
  simp only [bd_triangle]
  rw [sum_val]
  let w (a b : Fin 6) := word (ZMod 2) [a, b]
  change ∑ j, (w (tri j).2.1 (tri j).2.2 - w (tri j).1 (tri j).2.2 + w (tri j).1 (tri j).2.1) = 0
  have two : ∀ x : E (ZMod 2) (Fin 6), x + x = 0 := fun x => by
    rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
  have neg : ∀ x : E (ZMod 2) (Fin 6), -x = x := fun x => neg_eq_of_add_eq_zero_left (two x)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, tri, sub_eq_add_neg, neg]
  refine Eq.trans ?_ (two (w 0 1 + w 0 2 + w 0 3 + w 0 4 + w 0 5 + w 1 2 + w 1 3 + w 1 4 + w 1 5 +
    w 2 3 + w 2 4 + w 2 5 + w 3 4 + w 3 5 + w 4 5))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  abel

/-- `f ∪ f` is 1 on exactly three triangles. -/
lemma square_sum : cup (ofOrder plane) (show 1 + 1 = 2 from rfl) f f whole = 1 := by
  rw [whole, map_sum, Finset.sum_congr rfl fun j _ => by
    rw [cup_triangle (ofOrder plane) _ _ _ _ _ (tri_face j) (by
      have := tri_lt j
      have := this.1.trans this.2
      simp_all [ofOrder]), f_edge _ _ _ (tri_lt j).1, f_edge _ _ _ (tri_lt j).2]]
  decide +kernel

/-- top.cohomology.false-square.witness. The square of the class of `f` is not 0, so the claim
fails. By the rule for exchanging factors twice a square is 0. -/
theorem false_square :
    (∃ x : (chains (ZMod 2) plane).HC 1, ∀ o : Directions plane,
      prod o (show 1 + 1 = 2 from rfl) x x ≠ 0) ∧
    (¬ ∀ (V : Type) [Finite V] [DecidableEq V] (K : Complex V) (o : Directions K) (R : Type)
      [CommRing R] (x : (chains R K).HC 1), prod o (show 1 + 1 = 2 from rfl) x x = 0) ∧
    ∀ (V : Type) [Finite V] [DecidableEq V] (K : Complex V) (o : Directions K) (R : Type)
      [CommRing R] (x : (chains R K).HC 1),
      (2 : R) • prod o (show 1 + 1 = 2 from rfl) x x = 0 ∧
      (IsUnit (2 : R) → prod o (show 1 + 1 = 2 from rfl) x x = 0) := by
  have main : ∀ o : Directions plane, prod o (show 1 + 1 = 2 from rfl)
      (Cx.ccl ⟨f, f_cocycle⟩) (Cx.ccl ⟨f, f_cocycle⟩) ≠ 0 := by
    intro o
    rw [independent o (ofOrder plane), prod_ccl]
    intro h
    obtain ⟨u, hu⟩ := (Cx.ccl_zero _).mp h
    have e : (chains (ZMod 2) plane).δ 1 u whole = 1 :=
      (LinearMap.congr_fun hu whole).trans square_sum
    rw [Cx.δ_apply, whole_cycle, map_zero] at e
    exact zero_ne_one e
  refine ⟨⟨_, main⟩, fun h => main (ofOrder plane) (h _ _ _ _ _), ?_⟩
  intro V _ _ K o R _ x
  have two : (2 : R) • prod o (show 1 + 1 = 2 from rfl) x x = 0 := by
    have e := exchange o (show 1 + 1 = 2 from rfl) rfl x x
    rw [mul_one, pow_one, neg_one_smul] at e
    rw [two_smul]
    nth_rewrite 1 [e]
    exact neg_add_cancel _
  exact ⟨two, fun h => h.smul_eq_zero.mp two⟩
end Arche.Lessons.SimplicialCohomology.FalseSquare
