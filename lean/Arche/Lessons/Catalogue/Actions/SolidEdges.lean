import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic
import Arche.Lessons.Linear.SolidModels
import Arche.Lessons.Zoo.TetrahedronRotations
import Arche.Lessons.Zoo.CubeRotations

/-! Edges and faces of the five regular solids, read from supporting planes of the vertex sets.
The coordinates lie in the ring `ℤ[φ]`, so the finite comparisons are computations with integers. -/

namespace Arche.Lessons.Catalogue.Actions.SolidEdges

open Matrix Arche.Lessons.Linear.RotationGroupsOfSolids
noncomputable section
local notation "V" => (Fin 3 → ℝ)
local notation "φ" => Real.goldenRatio

/-- The set of vertices of `X` lying on a supporting plane of `X`. -/
def Section (X s : Set V) : Prop :=
  ∃ (n : V) (c : ℝ), (∀ x ∈ X, x ⬝ᵥ n ≤ c) ∧ s = {x ∈ X | x ⬝ᵥ n = c}

/-- Edges of the solid with vertex set `X`: supporting planes that meet `X` in two points. -/
def edges (X : Set V) : Set (Set V) := {s | Section X s ∧ s.ncard = 2}

/-- Faces of the solid with vertex set `X`: supporting planes that meet `X` in at least three
points, but not in all of `X`. -/
def faces (X : Set V) : Set (Set V) := {s | Section X s ∧ 3 ≤ s.ncard ∧ s ≠ X}

/-! ### Arithmetic in `ℤ[φ]` -/

/-- The pair `(a, b)` stands for `a + b φ`. -/
abbrev Q := ℤ × ℤ
/-- Vectors with coordinates in `ℤ[φ]`. -/
abbrev Vec := Q × Q × Q

def re (a : Q) : ℝ := a.1 + a.2 * φ
def qm (a b : Q) : Q := (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1 + a.2 * b.2)
def qs (a : Q) (x : Vec) : Vec := (qm a x.1, qm a x.2.1, qm a x.2.2)
def qd (x y : Vec) : Q := qm x.1 y.1 + qm x.2.1 y.2.1 + qm x.2.2 y.2.2
def pt (x : Vec) : V := ![re x.1, re x.2.1, re x.2.2]

/-- A sufficient test for `0 < a + b φ`, from `8/5 < φ < 5/3`. -/
def Pos (a : Q) : Prop := (0 ≤ a.2 ∧ 0 < 5 * a.1 + 8 * a.2) ∨ (a.2 ≤ 0 ∧ 0 < 3 * a.1 + 5 * a.2)
instance (a : Q) : Decidable (Pos a) := by unfold Pos; infer_instance

theorem re_pos {a : Q} (h : Pos a) : 0 < re a := by
  have lo : (8/5 : ℝ) < φ := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hi : φ < (5/3 : ℝ) := by nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  unfold re
  rcases h with ⟨h, k⟩ | ⟨h, k⟩
  · have h' : (0 : ℝ) ≤ a.2 := by exact_mod_cast h
    have k' : (0 : ℝ) < 5 * a.1 + 8 * a.2 := by exact_mod_cast k
    nlinarith
  · have h' : (a.2 : ℝ) ≤ 0 := by exact_mod_cast h
    have k' : (0 : ℝ) < 3 * a.1 + 5 * a.2 := by exact_mod_cast k
    nlinarith

theorem re_zero : re 0 = 0 := by simp [re]
theorem re_add (a b : Q) : re (a + b) = re a + re b := by simp [re]; ring
theorem re_sub (a b : Q) : re (a - b) = re a - re b := by simp [re]; ring
theorem re_neg (a : Q) : re (-a) = -re a := by simp [re]; ring
theorem re_mul (a b : Q) : re (qm a b) = re a * re b := by
  simp only [re, qm]; push_cast
  linear_combination (-(a.2 : ℝ) * b.2) * Real.goldenRatio_sq

theorem pt_add (x y : Vec) : pt (x + y) = pt x + pt y := by
  funext i; fin_cases i <;> simp [pt, re_add]
theorem pt_sub (x y : Vec) : pt (x - y) = pt x - pt y := by
  funext i; fin_cases i <;> simp [pt, re_sub]
theorem pt_neg (x : Vec) : pt (-x) = -pt x := by
  funext i; fin_cases i <;> simp [pt, re_neg]
theorem pt_zero : pt 0 = 0 := by
  funext i; fin_cases i <;> simp [pt, re_zero]
theorem pt_smul (a : Q) (x : Vec) : pt (qs a x) = re a • pt x := by
  funext i; fin_cases i <;> simp [pt, qs, re_mul]
theorem pt_dot (x y : Vec) : pt x ⬝ᵥ pt y = re (qd x y) := by
  simp [pt, qd, dotProduct, Fin.sum_univ_three, re_add, re_mul]

/-- `pt` as a homomorphism of additive groups. -/
def ptHom : Vec →+ V := ⟨⟨pt, pt_zero⟩, pt_add⟩

/-- Points at positive squared distance are distinct. -/
theorem pt_ne {x y : Vec} (h : Pos (qd (x - y) (x - y))) : pt x ≠ pt y := by
  intro e
  have := re_pos h
  rw [← pt_dot, pt_sub, e, sub_self, zero_dotProduct] at this
  exact lt_irrefl _ this

/-! ### Recognising the edges -/

/-- Pairs of vertices at squared distance `m`, each pair once. -/
def pairs {n : ℕ} (v : Fin n → Vec) (m : Q) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun e => e.1 < e.2 ∧ qd (v e.1 - v e.2) (v e.1 - v e.2) = m

/-- The finite certificate. For a pair at squared distance `m` the sum of the two points is normal
to a supporting plane through these two vertices only. For any other pair, with `(α, β)` depending
on the distance, `α (vᵢ + vⱼ) = β vₐ + vₖ + vₗ` with `k` different from `i, j`, `0 ≤ β` and
`β + 2 ≤ 2 α`, and `-vᵢ` is a vertex. -/
def Good {n : ℕ} (v : Fin n → Vec) (m : Q) (coef : Q → Q × Q)
    (tab : Fin n → Fin n → Fin n × Fin n × Fin n) : Prop :=
  ∀ i j, i < j →
    if qd (v i - v j) (v i - v j) = m then
      qd (v j) (v i + v j) = qd (v i) (v i + v j) ∧
      ∀ k, k = i ∨ k = j ∨ Pos (qd (v i) (v i + v j) - qd (v k) (v i + v j))
    else
      let c := coef (qd (v i - v j) (v i - v j))
      let t := tab i j
      qs c.1 (v i + v j) = qs c.2 (v t.1) + v t.2.1 + v t.2.2 ∧
      t.2.1 ≠ i ∧ t.2.1 ≠ j ∧ (c.2 = 0 ∨ Pos c.2) ∧
      (c.1 + c.1 - c.2 - (2,0) = 0 ∨ Pos (c.1 + c.1 - c.2 - (2,0))) ∧ ∃ k, v k = -v i

instance {n : ℕ} (v : Fin n → Vec) (m : Q) (coef : Q → Q × Q)
    (tab : Fin n → Fin n → Fin n × Fin n × Fin n) : Decidable (Good v m coef tab) := by
  unfold Good; infer_instance

/-- Distinct labels give distinct points. -/
def Distinct {n : ℕ} (v : Fin n → Vec) : Prop := ∀ i j, i < j → Pos (qd (v i - v j) (v i - v j))
instance {n : ℕ} (v : Fin n → Vec) : Decidable (Distinct v) := by unfold Distinct; infer_instance

theorem injective {n : ℕ} {v : Fin n → Vec} (h : Distinct v) :
    Function.Injective fun i => pt (v i) := by
  intro i j e
  rcases lt_trichotomy i j with l | l | l
  · exact (pt_ne (h i j l) e).elim
  · exact l
  · exact (pt_ne (h j i l) e.symm).elim

theorem nonneg {a : Q} (h : a = 0 ∨ Pos a) : 0 ≤ re a := by
  rcases h with rfl | h
  · rw [re_zero]
  · exact (re_pos h).le

theorem edgesOf {n : ℕ} {v : Fin n → Vec} {m : Q} {coef : Q → Q × Q}
    {tab : Fin n → Fin n → Fin n × Fin n × Fin n} (dis : Distinct v) (good : Good v m coef tab) :
    edges (Set.range fun i => pt (v i)) =
      (fun e : Fin n × Fin n => ({pt (v e.1), pt (v e.2)} : Set V)) '' (pairs v m : Set _) := by
  have inj := injective dis
  ext s
  constructor
  · rintro ⟨⟨a, c, le, hs⟩, two⟩
    obtain ⟨x, y, ne, rfl⟩ := Set.ncard_eq_two.mp two
    have hx : x ∈ ({x, y} : Set V) := Or.inl rfl
    have hy : y ∈ ({x, y} : Set V) := Or.inr rfl
    rw [hs] at hx hy
    obtain ⟨⟨i, rfl⟩, fi⟩ := hx
    obtain ⟨⟨j, rfl⟩, fj⟩ := hy
    -- the statement for an ordered pair of labels
    have main (i j : Fin n) (l : i < j) (fi : pt (v i) ⬝ᵥ a = c) (fj : pt (v j) ⬝ᵥ a = c)
        (only : ∀ k, pt (v k) ⬝ᵥ a = c → k = i ∨ k = j) : (i, j) ∈ pairs v m := by
      by_contra no
      have far : ¬ qd (v i - v j) (v i - v j) = m := fun h =>
        no (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l, h⟩)
      have g := good i j l
      rw [ite_eq_right far] at g
      obtain ⟨eq, ki, kj, hb, hab, k, hk⟩ := g
      have e := congrArg (fun x => pt x ⬝ᵥ a) eq
      simp only [pt_add, pt_smul, smul_dotProduct, add_dotProduct, smul_eq_mul, fi, fj] at e
      have opp := le _ ⟨k, rfl⟩
      simp only [hk, pt_neg, neg_dotProduct, fi] at opp
      have b0 := nonneg hb
      have ab0 := nonneg hab
      simp only [re_sub, re_add, show re (2,0) = 2 by simp [re]] at ab0
      have la := le _ ⟨(tab i j).1, rfl⟩
      have lk := le _ ⟨(tab i j).2.1, rfl⟩
      have ll := le _ ⟨(tab i j).2.2, rfl⟩
      simp only at la lk ll
      have p1 := mul_nonneg b0 (sub_nonneg.mpr la)
      have p2 := mul_nonneg ab0 (show 0 ≤ c by linarith)
      have eqk : pt (v (tab i j).2.1) ⬝ᵥ a = c := by
        apply le_antisymm lk
        nlinarith
      rcases only _ eqk with h | h
      · exact ki h
      · exact kj h
    have only (k) (h : pt (v k) ⬝ᵥ a = c) : k = i ∨ k = j := by
      have : pt (v k) ∈ ({pt (v i), pt (v j)} : Set V) := by rw [hs]; exact ⟨⟨k, rfl⟩, h⟩
      exact this.imp (fun h => inj h) (fun h => inj h)
    rcases lt_trichotomy i j with l | l | l
    · exact ⟨(i, j), main i j l fi fj only, rfl⟩
    · exact (ne (by rw [l])).elim
    · exact ⟨(j, i), main j i l fj fi (fun k h => (only k h).symm), Set.pair_comm _ _⟩
  · rintro ⟨⟨i, j⟩, he, rfl⟩
    obtain ⟨-, l, near⟩ := Finset.mem_filter.mp he
    simp only at l near
    have g := good i j l
    rw [ite_eq_left near] at g
    obtain ⟨same, above⟩ := g
    refine ⟨⟨pt (v i + v j), re (qd (v i) (v i + v j)), ?_, ?_⟩,
      Set.ncard_eq_two.mpr ⟨_, _, fun h => l.ne (inj h), rfl⟩⟩
    · rintro _ ⟨k, rfl⟩
      simp only [pt_dot]
      rcases above k with rfl | rfl | h
      · exact le_rfl
      · rw [same]
      · have := re_pos h; rw [re_sub] at this; linarith
    · ext x
      constructor
      · rintro (rfl | rfl)
        · exact ⟨⟨i, rfl⟩, pt_dot _ _⟩
        · exact ⟨⟨j, rfl⟩, by rw [← same]; exact pt_dot _ _⟩
      · rintro ⟨⟨k, rfl⟩, h⟩
        simp only [pt_dot] at h
        rcases above k with rfl | rfl | p
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have := re_pos p; rw [re_sub] at this; linarith

theorem countEdges {n : ℕ} {v : Fin n → Vec} {m : Q} {coef : Q → Q × Q}
    {tab : Fin n → Fin n → Fin n × Fin n × Fin n} (dis : Distinct v) (good : Good v m coef tab) :
    (edges (Set.range fun i => pt (v i))).ncard = (pairs v m).card := by
  have inj := injective dis
  rw [edgesOf dis good, Set.InjOn.ncard_image, Set.ncard_coe_finset]
  rintro ⟨i, j⟩ h ⟨k, l⟩ h' e
  have a : i < j := (Finset.mem_filter.mp h).2.1
  have b : k < l := (Finset.mem_filter.mp h').2.1
  rcases Set.pair_eq_pair_iff.mp e with ⟨p, q⟩ | ⟨p, q⟩
  · have p := inj p; have q := inj q
    simp only at p q
    rw [p, q]
  · have p := inj p; have q := inj q
    simp only at p q
    rw [p, q] at a
    exact (lt_asymm a b).elim

/-! ### The five solids -/

/-- Vertices of the tetrahedron in the ring `ℤ[φ]`. -/
def vT : Fin 4 → Vec := ![
  ((1,0),(1,0),(1,0)), ((1,0),(-1,0),(-1,0)), ((-1,0),(1,0),(-1,0)),
  ((-1,0),(-1,0),(1,0))]

/-- Vertices of the cube in the ring `ℤ[φ]`. -/
def vC : Fin 8 → Vec := ![
  ((1,0),(1,0),(1,0)), ((-1,0),(1,0),(1,0)), ((1,0),(-1,0),(1,0)),
  ((1,0),(1,0),(-1,0)), ((-1,0),(-1,0),(-1,0)), ((1,0),(-1,0),(-1,0)),
  ((-1,0),(1,0),(-1,0)), ((-1,0),(-1,0),(1,0))]

/-- Witnesses for the pairs of vertices of the cube that are not edges, as `(a n + k) n + l`. -/
def tabC : Fin 8 → Fin 8 → ℕ := ![
  ![0,0,0,0,13,19,11,10],
  ![0,0,7,6,55,4,0,0],
  ![0,0,0,5,47,0,4,0],
  ![0,0,0,0,46,0,0,4],
  ![0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,28,20],
  ![0,0,0,0,0,0,0,12],
  ![0,0,0,0,0,0,0,0]]

/-- Vertices of the octahedron in the ring `ℤ[φ]`. -/
def vO : Fin 6 → Vec := ![
  ((1,0),(0,0),(0,0)), ((0,0),(1,0),(0,0)), ((0,0),(0,0),(1,0)),
  ((-1,0),(0,0),(0,0)), ((0,0),(-1,0),(0,0)), ((0,0),(0,0),(-1,0))]

/-- Witnesses for the pairs of vertices of the octahedron that are not edges, as `(a n + k) n + l`. -/
def tabO : Fin 6 → Fin 6 → ℕ := ![
  ![0,0,0,10,0,0],
  ![0,0,0,0,3,0],
  ![0,0,0,0,0,3],
  ![0,0,0,0,0,0],
  ![0,0,0,0,0,0],
  ![0,0,0,0,0,0]]

/-- Vertices of the icosahedron in the ring `ℤ[φ]`. -/
def vI : Fin 12 → Vec := ![
  ((0,0),(1,0),(0,1)), ((1,0),(0,1),(0,0)), ((-1,0),(0,1),(0,0)),
  ((0,-1),(0,0),(1,0)), ((0,0),(-1,0),(0,1)), ((0,1),(0,0),(1,0)),
  ((0,0),(-1,0),(0,-1)), ((-1,0),(0,-1),(0,0)), ((1,0),(0,-1),(0,0)),
  ((0,1),(0,0),(-1,0)), ((0,0),(1,0),(0,-1)), ((0,-1),(0,0),(-1,0))]

/-- Witnesses for the pairs of vertices of the icosahedron that are not edges, as `(a n + k) n + l`. -/
def tabI : Fin 12 → Fin 12 → ℕ := ![
  ![0,0,0,0,0,0,19,40,53,17,14,27],
  ![0,0,0,2,5,0,118,6,69,0,0,34],
  ![0,0,0,0,3,1,131,47,6,22,0,0],
  ![0,0,0,0,0,4,95,0,55,6,35,0],
  ![0,0,0,0,0,0,92,0,0,68,6,43],
  ![0,0,0,0,0,0,105,56,0,0,21,6],
  ![0,0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,80,83,0],
  ![0,0,0,0,0,0,0,0,0,0,81,79],
  ![0,0,0,0,0,0,0,0,0,0,0,82],
  ![0,0,0,0,0,0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,0,0,0,0,0,0]]

/-- Vertices of the dodecahedron in the ring `ℤ[φ]`. -/
def vD : Fin 20 → Vec := ![
  ((1,0),(1,0),(1,0)), ((0,0),(0,1),(-1,1)), ((-1,0),(1,0),(1,0)),
  ((1,-1),(0,0),(0,1)), ((-1,1),(0,0),(0,1)), ((1,0),(-1,0),(1,0)),
  ((0,1),(-1,1),(0,0)), ((0,0),(0,1),(1,-1)), ((0,-1),(-1,1),(0,0)),
  ((-1,0),(-1,0),(1,0)), ((-1,0),(-1,0),(-1,0)), ((0,0),(0,-1),(1,-1)),
  ((1,0),(-1,0),(-1,0)), ((-1,1),(0,0),(0,-1)), ((1,-1),(0,0),(0,-1)),
  ((-1,0),(1,0),(-1,0)), ((0,-1),(1,-1),(0,0)), ((0,0),(0,-1),(-1,1)),
  ((0,1),(1,-1),(0,0)), ((1,0),(1,0),(-1,0))]

/-- Witnesses for the pairs of vertices of the dodecahedron that are not edges, as `(a n + k) n + l`. -/
def tabD : Fin 20 → Fin 20 → ℕ := ![
  ![0,0,464,1622,0,1738,0,539,67,45,31,92,119,158,33,59,29,78,2485,2427],
  ![0,0,0,804,43,66,159,0,955,88,54,10,13,135,179,2848,75,9,99,2806],
  ![0,0,0,0,1201,9,87,575,0,1376,195,70,10,34,156,3227,3269,96,25,15],
  ![0,0,0,0,0,1797,25,8,996,0,177,116,91,10,50,36,3648,3685,17,46],
  ![0,0,0,0,0,0,118,46,29,1317,71,198,137,12,10,8,57,2069,2006,38],
  ![0,0,0,0,0,0,7204,38,57,6864,192,7058,7437,131,218,10,71,0,0,12],
  ![0,0,0,0,0,0,0,7601,15,17,239,113,7479,7858,152,33,10,92,0,0],
  ![0,0,0,0,0,0,0,0,6022,36,173,219,134,7895,6279,0,54,10,13,0],
  ![0,0,0,0,0,0,0,0,0,6443,6695,194,235,150,6216,0,0,70,10,34],
  ![0,0,0,0,0,0,0,0,0,0,6637,7016,110,256,171,50,0,0,91,10],
  ![0,0,0,0,0,0,0,0,0,0,0,0,4674,5832,0,5776,0,4596,277,255],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,5014,4253,276,4197,0,4917,298],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,5411,219,297,4518,0,5338],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5759,235,218,4939,0],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4175,256,239,5355],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3414,171,134,3074],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3811,110,150],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2232,113],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2653],
  ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

/-- The three neighbours of each vertex of the dodecahedron. -/
def nb : Fin 20 → Fin 3 → Fin 20 := ![
  ![1,4,6], ![0,2,7], ![1,3,8], ![2,4,9], ![0,3,5], ![4,17,18], ![0,18,19], ![1,15,19], ![2,15,16], ![3,16,17], ![11,14,16], ![10,12,17], ![11,13,18], ![12,14,19], ![10,13,15], ![7,8,14], ![8,9,10], ![5,9,11], ![5,6,12], ![6,7,13]]

/-- The three faces at each vertex; the face `opp i k` does not contain the neighbour `nb i k`. -/
def opp : Fin 20 → Fin 3 → Fin 12 := ![
  ![5,1,0], ![2,1,0], ![3,2,0], ![4,3,0], ![4,5,0], ![8,5,4], ![9,1,5], ![10,1,2], ![11,3,2], ![7,4,3], ![11,7,6], ![8,7,6], ![9,8,6], ![10,9,6], ![10,11,6], ![11,10,2], ![7,11,3], ![7,8,4], ![9,8,5], ![10,9,1]]

/-- Read a witness from its number. -/
def decode (n : ℕ) [NeZero n] (c : ℕ) : Fin n × Fin n × Fin n :=
  (Fin.ofNat n (c / (n * n)), Fin.ofNat n (c / n), Fin.ofNat n c)

/-- The multipliers `(α, β)`, chosen by the squared distance. -/
def coefD (d : Q) : Q × Q :=
  if d = (4,0) then ((1,1),(0,2)) else if d = (4,4) then ((0,1),0) else ((1,0),0)
def coefI (d : Q) : Q × Q := if d = (4,4) then ((0,1),0) else ((1,0),0)

theorem distinctD : Distinct vD := by decide +kernel
theorem distinctI : Distinct vI := by decide +kernel
theorem goodD : Good vD (8,-4) coefD (fun i j => decode 20 (tabD i j)) := by decide +kernel

theorem rangeBoth {n : ℕ} (a : Fin n → V) (v : Fin (n + n) → Vec)
    (h : ∀ i, pt (v (Fin.castAdd n i)) = a i) (k : ∀ i, pt (v (Fin.natAdd n i)) = -a i) :
    Set.range (fun i => pt (v i)) = both a := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => Or.inl ⟨i, (h i).symm⟩) (fun i => Or.inr ⟨i, (k i).symm⟩) i
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨_, h i⟩
    · exact ⟨_, k i⟩

theorem rangeT : Set.range (fun i => pt (vT i)) = tetra := by
  rw [← Zoo.TetrahedronRotations.vertices]
  congr 1
  funext i j
  fin_cases i <;> fin_cases j <;> norm_num [pt, re, vT, Zoo.TetrahedronRotations.v]

theorem rangeC : Set.range (fun i => pt (vC i)) = cube := by
  rw [Zoo.CubeRotations.corners]
  refine rangeBoth (n := 4) _ vC (fun i => ?_) (fun i => ?_) <;> funext j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [pt, re, vC, Zoo.CubeRotations.corner, Fin.castAdd, Fin.natAdd, Fin.castLE]

theorem rangeO : Set.range (fun i => pt (vO i)) = oct := by
  have eq : oct = both e := by
    ext x
    constructor
    · rintro ⟨i, rfl | rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr rfl⟩
  rw [eq]
  refine rangeBoth (n := 3) _ vO (fun i => ?_) (fun i => ?_) <;> funext j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [pt, re, vO, e, Pi.single_apply, Fin.castAdd, Fin.natAdd, Fin.castLE]

theorem rangeI : Set.range (fun i => pt (vI i)) = ico := by
  refine rangeBoth (n := 6) u vI (fun i => ?_) (fun i => ?_) <;> funext j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [pt, re, vI, u, Fin.castAdd, Fin.natAdd, Fin.castLE]

theorem rangeD : Set.range (fun i => pt (vD i)) = dod := by
  refine rangeBoth (n := 10) w vD (fun i => ?_) (fun i => ?_) <;> funext j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [pt, re, vD, w, Fin.castAdd, Fin.natAdd, Fin.castLE] <;> ring

/-- The numbers of edges: 6, 12, 12, 30 and 30. -/
theorem edgeCounts : (edges tetra).ncard = 6 ∧ (edges cube).ncard = 12 ∧ (edges oct).ncard = 12 ∧
    (edges dod).ncard = 30 ∧ (edges ico).ncard = 30 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← rangeT, countEdges (m := (8,0)) (coef := fun _ => 0) (tab := fun _ _ => 0)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [← rangeC, countEdges (m := (4,0)) (coef := fun _ => ((1,0),0))
      (tab := fun i j => decode 8 (tabC i j)) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [← rangeO, countEdges (m := (2,0)) (coef := fun _ => ((1,0),0))
      (tab := fun i j => decode 6 (tabO i j)) (by decide +kernel) (by decide +kernel)]
    decide +kernel
  · rw [← rangeD, countEdges distinctD goodD]
    decide +kernel
  · rw [← rangeI, countEdges (m := (4,0)) (coef := coefI)
      (tab := fun i j => decode 12 (tabI i j)) distinctI (by decide +kernel)]
    decide +kernel

/-! ### The faces of the dodecahedron -/

/-- How far the vertex `j` lies below the supporting plane with normal the icosahedral vertex `m`. -/
def depth (j : Fin 20) (m : Fin 12) : Q := (1,1) - qd (vD j) (vI m)

/-- Labels of the five vertices on that plane. -/
def pentagon (m : Fin 12) : Finset (Fin 20) := Finset.univ.filter fun j => depth j m = 0

/-- The corresponding face. -/
def facet (m : Fin 12) : Set V := (fun j => pt (vD j)) '' (pentagon m : Set (Fin 20))

theorem depthSign : ∀ j m, depth j m = 0 ∨ Pos (depth j m) := by decide +kernel
theorem five : ∀ m, (pentagon m).card = 5 := by decide +kernel
/-- Every vertex in the coordinates of the corner at the vertex `i`. -/
theorem cornerCoordinates : ∀ i j, (vD j - vD i) + (vD j - vD i) =
    qs (depth j (opp i 0)) (vD (nb i 0) - vD i) + qs (depth j (opp i 1)) (vD (nb i 1) - vD i) +
      qs (depth j (opp i 2)) (vD (nb i 2) - vD i) := by decide +kernel
/-- Two faces at a vertex share at most two vertices. -/
theorem share : ∀ i k l, k ≠ l →
    (Finset.univ.filter fun j => depth j (opp i k) = 0 ∧ depth j (opp i l) = 0).card ≤ 2 := by
  decide +kernel

theorem depth_eq (j m) : re (depth j m) = re (1,1) - pt (vD j) ⬝ᵥ pt (vI m) := by
  rw [depth, re_sub, pt_dot]

theorem depth_zero (j m) : re (depth j m) = 0 ↔ depth j m = 0 := by
  refine ⟨fun h => (depthSign j m).resolve_right fun p => (re_pos p).ne' h, fun h => ?_⟩
  rw [h, re_zero]

/-- The faces of the dodecahedron are the twelve pentagons on the planes normal to the vertices of
the dual icosahedron. -/
theorem facesOfDodecahedron : faces dod = Set.range facet := by
  have inj := injective distinctD
  rw [← rangeD]
  ext s
  constructor
  · rintro ⟨⟨a, c, le, hs⟩, three, proper⟩
    have mem (j : Fin 20) : pt (vD j) ∈ s ↔ pt (vD j) ⬝ᵥ a = c := by
      rw [hs]; exact ⟨fun h => h.2, fun h => ⟨⟨j, rfl⟩, h⟩⟩
    have sub : s ⊆ Set.range fun j => pt (vD j) := by rw [hs]; exact fun _ h => h.1
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (show s.ncard ≠ 0 by omega)
    obtain ⟨i, rfl⟩ := sub hx
    have fi := (mem i).mp hx
    -- slopes along the three edges at the vertex
    let g : Fin 3 → ℝ := fun k => c - pt (vD (nb i k)) ⬝ᵥ a
    have g0 (k) : 0 ≤ g k := sub_nonneg.mpr (le _ ⟨_, rfl⟩)
    let t : Fin 20 → Fin 3 → ℝ := fun j k => re (depth j (opp i k))
    have t0 (j k) : 0 ≤ t j k := nonneg (depthSign _ _)
    have expand (j) : 2 * (c - pt (vD j) ⬝ᵥ a) = ∑ k, t j k * g k := by
      have e := congrArg (fun x => pt x ⬝ᵥ a) (cornerCoordinates i j)
      simp only [pt_add, pt_sub, pt_smul, smul_dotProduct, add_dotProduct, sub_dotProduct,
        smul_eq_mul, fi] at e
      rw [Fin.sum_univ_three]
      simp only [t, g]
      linear_combination -e
    have test (j) : pt (vD j) ∈ s ↔ ∀ k, t j k * g k = 0 := by
      have z := Finset.sum_eq_zero_iff_of_nonneg
        (fun k (_ : k ∈ Finset.univ) => mul_nonneg (t0 j k) (g0 k))
      rw [mem]
      constructor
      · intro h k
        refine z.mp ?_ k (Finset.mem_univ k)
        rw [← expand, h, sub_self, mul_zero]
      · intro h
        have := z.mpr fun k _ => h k
        rw [← expand] at this
        linarith
    by_cases two : ∃ k l, k ≠ l ∧ g k ≠ 0 ∧ g l ≠ 0
    · obtain ⟨k, l, ne, hk, hl⟩ := two
      have small : s ⊆ (fun j => pt (vD j)) ''
          ((Finset.univ.filter fun j => depth j (opp i k) = 0 ∧ depth j (opp i l) = 0 :
            Finset (Fin 20)) : Set (Fin 20)) := by
        intro x hx
        obtain ⟨j, rfl⟩ := sub hx
        have h := (test j).mp hx
        refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩), rfl⟩
        · exact (depth_zero _ _).mp ((mul_eq_zero.mp (h k)).resolve_right hk)
        · exact (depth_zero _ _).mp ((mul_eq_zero.mp (h l)).resolve_right hl)
      have a := Set.ncard_le_ncard small ((Finset.finite_toSet _).image _)
      have b := Set.ncard_image_le (f := fun j => pt (vD j)) (Finset.finite_toSet
        (Finset.univ.filter fun j => depth j (opp i k) = 0 ∧ depth j (opp i l) = 0))
      rw [Set.ncard_coe_finset] at b
      have := share i k l ne
      omega
    by_cases one : ∃ k, g k ≠ 0
    · obtain ⟨k, hk⟩ := one
      have rest (l) (h : l ≠ k) : g l = 0 := by
        by_contra hl; exact two ⟨l, k, h, hl, hk⟩
      refine ⟨opp i k, ?_⟩
      ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have z := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        refine (test j).mpr fun l => ?_
        by_cases h : l = k
        · rw [h, show t j k = 0 from (depth_zero _ _).mpr z, zero_mul]
        · rw [rest l h, mul_zero]
      · intro hx
        obtain ⟨j, rfl⟩ := sub hx
        have z := ((mul_eq_zero.mp ((test j).mp hx k)).resolve_right hk)
        exact ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (depth_zero _ _).mp z⟩), rfl⟩
    · refine (proper (Set.Subset.antisymm sub ?_)).elim
      rintro _ ⟨j, rfl⟩
      refine (test j).mpr fun k => ?_
      have : g k = 0 := by by_contra h; exact one ⟨k, h⟩
      rw [this, mul_zero]
  · rintro ⟨m, rfl⟩
    have size : (facet m).ncard = 5 := by
      rw [facet, Set.ncard_image_of_injective _ inj, Set.ncard_coe_finset, five]
    refine ⟨⟨pt (vI m), re (1,1), ?_, ?_⟩, by omega, fun h => ?_⟩
    · rintro _ ⟨j, rfl⟩
      have := nonneg (depthSign j m)
      rw [depth_eq] at this
      exact sub_nonneg.mp this
    · ext x
      constructor
      · rintro ⟨j, hj, rfl⟩
        have z := (depth_zero _ _).mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).2
        rw [depth_eq] at z
        exact ⟨⟨j, rfl⟩, (sub_eq_zero.mp z).symm⟩
      · rintro ⟨⟨j, rfl⟩, h⟩
        refine ⟨j, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
        rw [← depth_zero, depth_eq]
        exact sub_eq_zero.mpr (Eq.symm h)
    · rw [h, Set.ncard_range_of_injective inj, Nat.card_fin] at size
      omega

end
end Arche.Lessons.Catalogue.Actions.SolidEdges
