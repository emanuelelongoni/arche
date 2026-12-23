import Arche.Lessons.Rigidity.Maxwell
import Arche.Lessons.Rigidity.Henneberg
import Arche.Lessons.Rank.Minors
import Mathlib.Algebra.MvPolynomial.Funext

/-! Steps 1 to 6 of geo.rigidity.laman.proof: rank and rigidity, the counts for independent rods,
good positions, and the two moves. -/

open Matrix Module
open scoped Classical

noncomputable section
namespace Arche.Lessons.Rigidity.Placement
open Shared Counts Henneberg

universe u
variable {V : Type u}

/-- The rods are independent: the rows of the matrix are linearly independent. -/
def Indep (G : SimpleGraph V) (p : V → Fin 2 → ℝ) : Prop :=
  LinearIndependent ℝ (rigidityMatrix G p).row

/-- A linear relation between the rows is a stress. -/
lemma indep_iff [Fintype V] (G : SimpleGraph V) (p : V → Fin 2 → ℝ) :
    Indep G p ↔ stresses G p = ⊥ := by
  rw [Indep, ← Matrix.vecMul_injective_iff, eq_bot_iff]
  have key : ∀ ω : G.edgeSet → ℝ, ω ᵥ* rigidityMatrix G p = 0 ↔ ω ∈ stresses G p := by
    intro ω
    constructor
    · intro h x
      funext i
      rw [← vecMul_rigidityMatrix, h]; rfl
    · intro h
      funext ⟨x, i⟩
      rw [vecMul_rigidityMatrix, h x]; rfl
  constructor
  · intro h ω hω
    exact h (by simpa using (key ω).2 hω)
  · intro h ω η hη
    have : (ω - η) ᵥ* rigidityMatrix G p = 0 := by rw [sub_vecMul]; exact sub_eq_zero.2 hη
    exact sub_eq_zero.1 (h ((key _).1 this))

/-- Independent rods: the rank is the number of the rods. -/
lemma rank_of_indep [Fintype V] {G : SimpleGraph V} {p : V → Fin 2 → ℝ} (h : Indep G p) :
    (rigidityMatrix G p).rank = G.edgeSet.ncard := by
  rw [← Maxwell.finrank_stresses G p, (indep_iff G p).1 h, finrank_bot, add_zero]

/-! Step 1. -/

/-- For `n ≥ 2` joints the rank is at most `2n-3`, with equality exactly for rigid frameworks. -/
lemma rank_rigid [Fintype V] (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) (p : V → Fin 2 → ℝ) :
    (rigidityMatrix G p).rank + 3 ≤ 2 * Fintype.card V ∧
      (InfRigid G p ↔ (rigidityMatrix G p).rank + 3 = 2 * Fintype.card V) := by
  have hr := Maxwell.finrank_motions G p
  by_cases hp : ∃ x y, p x ≠ p y
  · obtain ⟨x, y, hxy⟩ := hp
    have hT : finrank ℝ (Maxwell.trivials p) = 3 :=
      Maxwell.finrank_trivials_eq (Maxwell.injective_of_plane hxy)
    have hle := Submodule.finrank_mono (Maxwell.trivials_le G p)
    refine ⟨by omega, fun h => ?_, fun h => ?_⟩
    · have : motions G p = Maxwell.trivials p := le_antisymm
        (fun u hu => Maxwell.mem_trivials.2 (h u hu)) (Maxwell.trivials_le G p)
      rw [this] at hr
      omega
    · have : Maxwell.trivials p = motions G p :=
        Submodule.eq_of_le_of_finrank_eq (Maxwell.trivials_le G p) (by omega)
      exact fun u hu => Maxwell.mem_trivials.1 (this ▸ hu)
  · -- all joints at one place: the matrix is `0`
    push Not at hp
    have h0 : rigidityMatrix G p = 0 := by
      ext ⟨e, he⟩ c
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := he
        change rigidityMatrix G p (rod hxy) c = 0
        rw [rigidityMatrix_apply, hp x y]; simp
    rw [h0, rank_zero] at *
    refine ⟨by omega, fun h => ?_, fun h => by omega⟩
    exfalso
    obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.1 hn
    obtain ⟨A, -, b, hu⟩ := h (fun v _ => if v = x then 1 else 0) (by
      intro v w _; rw [hp v w, sub_self, zero_dotProduct])
    have h1 := congrFun (hu x) 0
    have h2 := congrFun (hu y) 0
    rw [hp y x, ← h1] at h2
    simp [hxy.symm] at h2

/-! Step 2. -/

/-- The part of the framework with the joints `W`. -/
lemma indep_part [Fintype V] {G : SimpleGraph V} {p : V → Fin 2 → ℝ} (h : Indep G p)
    (W : Finset V) : Indep (G.comap (Subtype.val : W → V)) (fun x => p x) := by
  let f : (G.comap (Subtype.val : W → V)).edgeSet ↪ G.edgeSet :=
    (SimpleGraph.Embedding.comap (Function.Embedding.subtype (· ∈ W)) G).mapEdgeSet
  -- extension of a row by zeros
  let L : (W × Fin 2 → ℝ) →ₗ[ℝ] (V × Fin 2 → ℝ) :=
    { toFun := fun r c => if h : c.1 ∈ W then r (⟨c.1, h⟩, c.2) else 0
      map_add' := fun r s => by funext c; by_cases h : c.1 ∈ W <;> simp [h]
      map_smul' := fun t r => by funext c; by_cases h : c.1 ∈ W <;> simp [h] }
  have hf := h.comp f f.injective
  refine LinearIndependent.of_comp L ?_
  have hrows : L ∘ (rigidityMatrix (G.comap (Subtype.val : W → V)) (fun x => p x)).row =
      (rigidityMatrix G p).row ∘ f := ?_
  · rw [hrows]; exact hf
  funext ⟨e, he⟩ c
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x.1 y.1 := he
    have hW : (G.comap (Subtype.val : W → V)).Adj x y := he
    change (if h : c.1 ∈ W then rigidityMatrix (G.comap (Subtype.val : W → V)) (fun x => p x)
      (rod hW) (⟨c.1, h⟩, c.2) else 0) =
      rigidityMatrix G p (rod hxy) c
    rw [rigidityMatrix_apply]
    by_cases h : c.1 ∈ W
    · simp only [h, dite_true]
      rw [rigidityMatrix_apply _ _ hW]
      simp only [Subtype.ext_iff]
    · have hx : c.1 ≠ x := fun k => h (k ▸ x.2)
      have hy : c.1 ≠ y := fun k => h (k ▸ y.2)
      simp only [h, dite_false, hx, hy, ite_false, sub_self, mul_zero]

/-- Independent rods satisfy the counts. -/
lemma counts_of_indep [Fintype V] {G : SimpleGraph V} {p : V → Fin 2 → ℝ} (h : Indep G p)
    (W : Finset V) (hW : 2 ≤ W.card) : inside G W ≤ 2 * W.card - 3 := by
  have hi := indep_part h W
  have h1 := rank_of_indep hi
  have h2 := (rank_rigid (by simpa using hW) (G.comap (Subtype.val : W → V)) (fun x => p x)).1
  have h3 := inside_map (G.comap (Subtype.val : W → V)) G (Function.Embedding.subtype _)
    (fun _ _ => Iff.rfl) Finset.univ
  have h4 : (Finset.univ : Finset W).map (Function.Embedding.subtype _) = W := by ext; simp
  rw [h4, inside_univ] at h3
  rw [Fintype.card_coe] at h2
  omega

/-! Step 3. -/

/-- The value of an integer polynomial in the coordinates of the joints. -/
abbrev value (p : V → Fin 2 → ℝ) (F : MvPolynomial (V × Fin 2) ℤ) : ℝ :=
  MvPolynomial.aeval (fun c : V × Fin 2 => p c.1 c.2) F

/-- A polynomial that is not `0` is not `0` at some point. -/
lemma exists_value_ne {F : MvPolynomial (V × Fin 2) ℤ} (hF : F ≠ 0) :
    ∃ p : V → Fin 2 → ℝ, value p F ≠ 0 := by
  by_contra hn
  push Not at hn
  apply hF
  apply MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro q
  have := hn (fun x i => q (x, i))
  rw [value, MvPolynomial.aeval_def] at this
  rw [MvPolynomial.eval_map, map_zero, ← this]
  rfl

/-- The matrix with the coordinates as variables. -/
def symbolic (G : SimpleGraph V) : Matrix G.edgeSet (V × Fin 2) (MvPolynomial (V × Fin 2) ℤ) :=
  rigidityMatrix G fun x i => MvPolynomial.X (x, i)

lemma value_symbolic (G : SimpleGraph V) (p : V → Fin 2 → ℝ) (e : G.edgeSet) (c : V × Fin 2) :
    value p (symbolic G e c) = rigidityMatrix G p e c := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := he
    change value p (rigidityMatrix G _ (rod hxy) c) = rigidityMatrix G p (rod hxy) c
    rw [rigidityMatrix_apply, rigidityMatrix_apply]
    simp only [value, map_mul, map_sub, MvPolynomial.aeval_X]
    split_ifs <;> simp

/-- Some determinant formed with all rows is not `0` at `q`. It is a polynomial with integer
coefficients, and the rows are independent wherever it is not `0`. -/
lemma determinant [Fintype V] {G : SimpleGraph V} {q : V → Fin 2 → ℝ} (h : Indep G q) :
    ∃ F : MvPolynomial (V × Fin 2) ℤ, value q F ≠ 0 ∧ ∀ p, value p F ≠ 0 → Indep G p := by
  let k := Fintype.card G.edgeSet
  let e : Fin k ≃ G.edgeSet := (Fintype.equivFin _).symm
  let c : Fin (Fintype.card (V × Fin 2)) ≃ V × Fin 2 := (Fintype.equivFin _).symm
  let A := fun p : V → Fin 2 → ℝ => (rigidityMatrix G p).submatrix e c
  have hA : ∀ p, (A p).rank = (rigidityMatrix G p).rank := fun p => rank_submatrix _ e c
  have hq : k ≤ (A q).rank := by
    rw [hA, rank_of_indep h, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  obtain ⟨i, j, hdet⟩ := (Rank.Minors.minors (A q) k).2 hq
  let F := (((symbolic G).submatrix e c).submatrix i j).det
  have hF : ∀ p, value p F = ((A p).submatrix i j).det := by
    intro p
    change (MvPolynomial.aeval _) (Matrix.det _) = _
    rw [AlgHom.map_det]
    congr 1
    ext a b
    exact value_symbolic G p _ _
  refine ⟨F, by rw [hF]; exact hdet, fun p hp => ?_⟩
  rw [hF] at hp
  have hr := (Rank.Minors.minors (A p) k).1 ⟨i, j, hp⟩
  rw [hA] at hr
  rw [Indep, linearIndependent_iff_card_le_finrank_span]
  rwa [Set.finrank, finrank_span_range_row]

/-- The determinant of two vectors in the plane. -/
def det₂ (v w : Fin 2 → ℝ) : ℝ := v 0 * w 1 - v 1 * w 0

/-- No two joints at one place, and no three joints on a line. -/
def General (p : V → Fin 2 → ℝ) : Prop :=
  (∀ x y, x ≠ y → p x ≠ p y) ∧
    ∀ x y z, x ≠ y → x ≠ z → y ≠ z → det₂ (p y - p x) (p z - p x) ≠ 0

/-- The difference of the first coordinates. -/
def apart (x y : V) : MvPolynomial (V × Fin 2) ℤ := .X (x, 0) - .X (y, 0)

/-- The determinant for three joints. -/
def area (x y z : V) : MvPolynomial (V × Fin 2) ℤ :=
  (.X (y, 0) - .X (x, 0)) * (.X (z, 1) - .X (x, 1)) -
    (.X (y, 1) - .X (x, 1)) * (.X (z, 0) - .X (x, 0))

lemma value_apart (p : V → Fin 2 → ℝ) (x y : V) : value p (apart x y) = p x 0 - p y 0 := by
  simp [apart]

lemma value_area (p : V → Fin 2 → ℝ) (x y z : V) :
    value p (area x y z) = det₂ (p y - p x) (p z - p x) := by
  simp [area, det₂]

lemma ne_zero_of_value {p : V → Fin 2 → ℝ} {F : MvPolynomial (V × Fin 2) ℤ} (h : value p F ≠ 0) :
    F ≠ 0 := by rintro rfl; exact h (map_zero _)

lemma apart_ne {x y : V} (h : x ≠ y) : apart x y ≠ 0 :=
  ne_zero_of_value (p := fun v _ => if v = x then 1 else 0) (by
    rw [value_apart]; simp [h.symm])

lemma area_ne {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : area x y z ≠ 0 :=
  ne_zero_of_value (p := fun v => ![if v = y then 1 else 0, if v = z then 1 else 0]) (by
    rw [value_area]; simp [det₂, hxy, hxz, hyz])

/-- From one position with independent rods to one that is also in general position. -/
lemma general_position [Fintype V] {G : SimpleGraph V} {q : V → Fin 2 → ℝ} (h : Indep G q) :
    ∃ p, Indep G p ∧ General p := by
  obtain ⟨F₁, h1, h2⟩ := determinant h
  let F := F₁ * (∏ x : V, ∏ y : V, if x ≠ y then apart x y else 1) *
    ∏ x : V, ∏ y : V, ∏ z : V, if x ≠ y ∧ x ≠ z ∧ y ≠ z then area x y z else 1
  have hF : F ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (ne_zero_of_value h1) ?_) ?_
    · refine Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun y _ => ?_
      split_ifs with hxy
      · exact apart_ne hxy
      · exact one_ne_zero
    · refine Finset.prod_ne_zero_iff.2 fun x _ => Finset.prod_ne_zero_iff.2 fun y _ =>
        Finset.prod_ne_zero_iff.2 fun z _ => ?_
      split_ifs with hxyz
      · exact area_ne hxyz.1 hxyz.2.1 hxyz.2.2
      · exact one_ne_zero
  obtain ⟨p, hp⟩ := exists_value_ne hF
  simp only [F, value, map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff,
    Finset.mem_univ, true_implies] at hp
  obtain ⟨⟨p1, p2⟩, p3⟩ := hp
  refine ⟨p, h2 p p1, fun x y hxy he => ?_, fun x y z hxy hxz hyz => ?_⟩
  · have := p2 x y
    rw [ite_eq_left hxy] at this
    exact this ((value_apart p x y).trans (by rw [he, sub_self]))
  · have := p3 x y z
    rw [ite_eq_left ⟨hxy, hxz, hyz⟩] at this
    rw [← value_area]
    exact this

/-! Steps 4 and 5. -/

/-- Two vectors with a determinant that is not `0` are linearly independent. -/
lemma both_zero {v w : Fin 2 → ℝ} (h : det₂ v w ≠ 0) {s t : ℝ} (hst : s • v + t • w = 0) :
    s = 0 ∧ t = 0 := by
  have e0 := congrFun hst 0
  have e1 := congrFun hst 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
  constructor
  · refine (mul_eq_zero.1 (?_ : s * det₂ v w = 0)).resolve_right h
    rw [det₂]; linear_combination w 1 * e0 - w 0 * e1
  · refine (mul_eq_zero.1 (?_ : t * det₂ v w = 0)).resolve_right h
    rw [det₂]; linear_combination v 0 * e1 - v 1 * e0

/-- The position with the new joint at `z`. -/
def place (p : V → Fin 2 → ℝ) (z : Fin 2 → ℝ) (o : Option V) : Fin 2 → ℝ := o.elim z p

/-- Step 4: the new joint is placed outside the line through `p(a)` and `p(b)`. -/
lemma first_indep [Fintype V] {G : SimpleGraph V} {p : V → Fin 2 → ℝ} (h : Indep G p) {a b : V}
    (hab : a ≠ b) {z : Fin 2 → ℝ} (hz : det₂ (z - p a) (z - p b) ≠ 0) :
    Indep (firstMove G a b) (place p z) := by
  rw [indep_iff, stresses_eq_bot_iff] at h ⊢
  intro w hw
  -- the balance at the new joint
  have off : ∀ y, y ≠ a → y ≠ b → w none (some y) = 0 := fun y ha hb =>
    hw.off _ _ (by rintro (h | h); exacts [ha h, hb h])
  have hb := hw.balance none
  rw [Fintype.sum_option, sub_self, smul_zero, zero_add,
    ← Finset.sum_subset (Finset.subset_univ {a, b}) (fun y _ hy => by
      rw [off y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy), zero_smul]),
    Finset.sum_pair hab] at hb
  obtain ⟨za, zb⟩ := both_zero hz hb
  have hnone : ∀ y, w none (some y) = 0 := by
    intro y
    by_cases ha : y = a
    · rw [ha, za]
    by_cases hb : y = b
    · rw [hb, zb]
    exact off y ha hb
  -- so `w` is a stress of the old framework
  have hold := h (fun x y => w (some x) (some y)) ⟨fun x y => hw.symm _ _, fun x y hxy =>
    hw.off _ _ hxy, fun x => by
      have := hw.balance (some x)
      rwa [Fintype.sum_option, hw.symm, hnone, zero_smul, zero_add] at this⟩
  rintro (_ | x) (_ | y)
  · exact hw.off _ _ ((firstMove G a b).loopless.irrefl none)
  · exact hnone y
  · rw [hw.symm]; exact hnone x
  · exact hold x y

/-- Step 5: the new joint is placed at the midpoint of `p(a)` and `p(b)`. -/
lemma second_indep [Fintype V] {G : SimpleGraph V} {p : V → Fin 2 → ℝ} (h : Indep G p) {a b c : V}
    (hab : G.Adj a b) (hca : c ≠ a) (hcb : c ≠ b) (hline : det₂ (p b - p a) (p c - p a) ≠ 0) :
    Indep (secondMove G a b c) (place p ((1 / 2 : ℝ) • (p a + p b))) := by
  rw [indep_iff, stresses_eq_bot_iff] at h ⊢
  intro w hw
  set z := (1 / 2 : ℝ) • (p a + p b) with hz
  have off : ∀ y, y ≠ a → y ≠ b → y ≠ c → w none (some y) = 0 := fun y ha hb hc =>
    hw.off _ _ (by rintro (h | h | h); exacts [ha h, hb h, hc h])
  -- the balance at the new joint
  have hb := hw.balance none
  have hsum : ∀ f : V → Fin 2 → ℝ, ∑ y ∈ {a, b, c}, f y = f a + (f b + f c) := fun f => by
    rw [Finset.sum_insert (by simp [hab.ne, hca.symm]), Finset.sum_pair hcb.symm]
  rw [Fintype.sum_option, sub_self, smul_zero, zero_add,
    ← Finset.sum_subset (Finset.subset_univ {a, b, c}) (fun y _ hy => by
      rw [off y (by rintro rfl; simp at hy) (by rintro rfl; simp at hy)
        (by rintro rfl; simp at hy), zero_smul]), hsum] at hb
  have hb' : ((w none (some a) - w none (some b)) / 2) • (p b - p a) +
      w none (some c) • (z - p c) = 0 := by
    rw [← hb]
    funext i
    simp only [place, Option.elim, hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hdet : det₂ (p b - p a) (z - p c) ≠ 0 := by
    intro h0
    apply hline
    simp only [det₂, hz, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h0 ⊢
    linarith
  obtain ⟨zab, zc⟩ := both_zero hdet hb'
  have heq : w none (some b) = w none (some a) := by linarith
  -- the rods `za` and `zb` contribute what a rod `ab` with half of the number would contribute
  let t := w none (some a) / 2
  let w' : V → V → ℝ := fun x y =>
    w (some x) (some y) + if (x = a ∧ y = b) ∨ (x = b ∧ y = a) then t else 0
  have hold := h w' ⟨fun x y => ?_, fun x y hxy => ?_, fun x => ?_⟩
  · -- so all numbers are `0`
    have hrem : w (some a) (some b) = 0 := hw.off _ _ (by
      change ¬ (G.deleteEdges {s(a, b)}).Adj a b
      simp [SimpleGraph.deleteEdges_adj])
    have ht : t = 0 := by simpa [w', hrem] using hold a b
    have za : w none (some a) = 0 := by simpa [t] using ht
    have hnone : ∀ y, w none (some y) = 0 := by
      intro y
      by_cases ha : y = a
      · rw [ha, za]
      by_cases hb : y = b
      · rw [hb, heq, za]
      by_cases hc : y = c
      · rw [hc, zc]
      exact off y ha hb hc
    rintro (_ | x) (_ | y)
    · exact hw.off _ _ ((secondMove G a b c).loopless.irrefl none)
    · exact hnone y
    · rw [hw.symm]; exact hnone x
    · simpa [w', ht] using hold x y
  · simp only [w', hw.symm (some x) (some y)]
    congr 2
    apply propext; tauto
  · have h1 : ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      exacts [hxy hab, hxy hab.symm]
    have h2 : w (some x) (some y) = 0 := hw.off _ _ (fun k => hxy
      (SimpleGraph.deleteEdges_le _ k))
    simp [w', h1, h2]
  · have hx := hw.balance (some x)
    rw [Fintype.sum_option] at hx
    simp only [w', add_smul, Finset.sum_add_distrib]
    rw [← hx, add_comm]
    congr 1
    rw [hw.symm (some x) none]
    by_cases ha : x = a
    · subst ha
      rw [Finset.sum_eq_single b (fun y _ hy => by simp [hy, hab.ne]) (by simp)]
      funext i
      simp [place, hz, t]; ring
    by_cases hb : x = b
    · subst hb
      rw [Finset.sum_eq_single a (fun y _ hy => by simp [hy, hab.ne.symm]) (by simp), heq]
      funext i
      simp [place, hz, t]; ring
    · have h0 : w none (some x) = 0 := by
        by_cases hc : x = c
        · rw [hc, zc]
        · exact off x ha hb hc
      simp [h0, ha, hb]

/-! Step 6. -/

lemma edge_indep (h : Nat.card V = 2) : ∃ p, Indep (⊤ : SimpleGraph V) p := by
  have : Finite V := Nat.finite_of_card_ne_zero (by omega)
  have := Fintype.ofFinite V
  obtain ⟨x, y, hxy, hV⟩ := Nat.card_eq_two_iff.1 h
  have hu : (Finset.univ : Finset V) = {x, y} := by
    ext v; have : v ∈ ({x, y} : Set V) := hV ▸ Set.mem_univ v; simpa using this
  -- two different points
  let p : V → Fin 2 → ℝ := fun v _ => if v = x then 1 else 0
  refine ⟨p, ?_⟩
  rw [indep_iff, stresses_eq_bot_iff]
  intro w hw
  have hb := congrFun (hw.balance x) 0
  rw [hu, Finset.sum_pair hxy] at hb
  have h1 : w x y = 0 := by simpa [p, hxy.symm] using hb
  have h0 : ∀ v, w v v = 0 := fun v => hw.off v v (by simp)
  intro v v'
  have hv : v ∈ ({x, y} : Finset V) := hu ▸ Finset.mem_univ v
  have hv' : v' ∈ ({x, y} : Finset V) := hu ▸ Finset.mem_univ v'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
  rcases hv with rfl | rfl <;> rcases hv' with rfl | rfl
  · exact h0 _
  · exact h1
  · rw [hw.symm]; exact h1
  · exact h0 _

lemma iso_indep [Fintype V] {W : Type u} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {p : V → Fin 2 → ℝ} (h : Indep G p) : Indep H (p ∘ e.symm) := by
  rw [indep_iff, stresses_eq_bot_iff] at h ⊢
  intro w hw x y
  have := h (fun x y => w (e x) (e y)) ⟨fun x y => hw.symm _ _, fun x y hxy =>
    hw.off _ _ (fun k => hxy (e.map_adj_iff.1 k)), fun x => by
      have := hw.balance (e x)
      rw [← Equiv.sum_comp e.toEquiv] at this
      simpa using this⟩ (e.symm x) (e.symm y)
  simpa using this

/-- For every Laman graph there is a position with independent rods. -/
lemma laman_indep {G : SimpleGraph V} (h : IsLaman G) : ∃ p, Indep G p := by
  have hG := arises_of_laman _ rfl h
  clear h
  induction hG with
  | edge h => exact edge_indep h
  | first G a b hab hG ih =>
    have := (laman_of_arises hG).finite
    have := Fintype.ofFinite ‹_›
    obtain ⟨q, hq⟩ := ih
    obtain ⟨p, hp, hg⟩ := general_position hq
    -- a point outside the line through `p(a)` and `p(b)`
    refine ⟨_, first_indep hp hab (z := p a + ![-(p b - p a) 1, (p b - p a) 0]) ?_⟩
    intro h0
    apply hg.1 a b hab
    simp only [det₂, Pi.sub_apply, Pi.add_apply, cons_val_zero, cons_val_one] at h0
    have hs : (p b 0 - p a 0) ^ 2 + (p b 1 - p a 1) ^ 2 = 0 := by linarith
    have s0 : p b 0 - p a 0 = 0 := by nlinarith [sq_nonneg (p b 0 - p a 0), sq_nonneg (p b 1 - p a 1)]
    have s1 : p b 1 - p a 1 = 0 := by nlinarith [sq_nonneg (p b 0 - p a 0), sq_nonneg (p b 1 - p a 1)]
    funext i
    fin_cases i
    · exact (sub_eq_zero.1 s0).symm
    · exact (sub_eq_zero.1 s1).symm
  | second G a b c hab hca hcb hG ih =>
    have := (laman_of_arises hG).finite
    have := Fintype.ofFinite ‹_›
    obtain ⟨q, hq⟩ := ih
    obtain ⟨p, hp, hg⟩ := general_position hq
    exact ⟨_, second_indep hp hab hca hcb (hg.2 a b c hab.ne hca.symm hcb.symm)⟩
  | iso e hG ih =>
    have hL := laman_of_arises hG
    have := hL.finite
    have := (hL.iso e).finite
    have := Fintype.ofFinite ‹_›
    obtain ⟨p, hp⟩ := ih
    have := Fintype.ofFinite
    exact ⟨_, iso_indep e hp⟩

end Arche.Lessons.Rigidity.Placement
