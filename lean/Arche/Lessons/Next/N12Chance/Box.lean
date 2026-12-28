import Mathlib
import Arche.Lessons.Next.N12Chance.Symmetry

/-!
A box with its centre at the origin and its edges parallel to the axes, the rotations about the
centre that carry it to itself, and what they say about the chances of its six sides.
-/

noncomputable section
namespace Arche.Lessons.Next.N12Chance.Box
set_option linter.dupNamespace false
open Finset Matrix Arche.Lessons.FiniteChance.Space MulAction
open Arche.Lessons.Next.N12Chance.Symmetry

abbrev V := Fin 3 → ℝ
abbrev Rot := specialOrthogonalGroup (Fin 3) ℝ

/-- The three edge lengths. -/
structure Box where
  len : Fin 3 → ℝ
  pos : ∀ i, 0 < len i

def Box.body (b : Box) : Set V := {x | ∀ i, |x i| ≤ b.len i / 2}

/-- A side is given by an axis and a direction on it. -/
abbrev Side := Fin 3 × Bool

def sgn (e : Bool) : ℝ := if e then 1 else -1

/-- The unit vector that points out of the box at a side. -/
def normal (s : Side) : V := Pi.single s.1 (sgn s.2)

/-- The points of a side. -/
def Box.side (b : Box) (s : Side) : Set V := {x ∈ b.body | x ⬝ᵥ normal s = b.len s.1 / 2}

lemma dot_normal (x : V) (s : Side) : x ⬝ᵥ normal s = x s.1 * sgn s.2 := by
  simp [normal]

lemma normal_inj : Function.Injective normal := by
  rintro ⟨i, e⟩ ⟨j, f⟩ h
  have k := congrFun h i
  by_cases ij : i = j
  · subst ij
    cases e <;> cases f <;> simp [normal, sgn] at k ⊢ <;> norm_num at k
  · cases e <;> simp [normal, sgn, ij] at k

lemma mem_body (b : Box) (x : V) : x ∈ b.body ↔ ∀ s, x ⬝ᵥ normal s ≤ b.len s.1 / 2 := by
  simp only [Box.body, Set.mem_ofPred_eq, dot_normal, Prod.forall, Bool.forall_bool, sgn, abs_le]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨h, k⟩
    constructor <;> simp <;> linarith
  · rintro ⟨h, k⟩
    simp at h k
    constructor <;> linarith

lemma tm (M : Rot) : (M : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * M = 1 :=
  (mem_orthogonalGroup_iff' _ _).mp (mem_specialOrthogonalGroup_iff.mp M.2).1

lemma mt (M : Rot) : (M : Matrix (Fin 3) (Fin 3) ℝ) * (M : Matrix (Fin 3) (Fin 3) ℝ)ᵀ = 1 :=
  (mem_orthogonalGroup_iff _ _).mp (mem_specialOrthogonalGroup_iff.mp M.2).1

lemma dot_rot (M : Rot) (x y : V) : (M.1 *ᵥ x) ⬝ᵥ (M.1 *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, tm, one_mulVec]

lemma rot_inj (M : Rot) : Function.Injective (fun x : V => M.1 *ᵥ x) := by
  intro x y h
  have k := congrArg (fun z => M.1ᵀ *ᵥ z) h
  simpa [mulVec_mulVec, tm] using k

/-- The rotations that carry the box to itself. -/
def rotations (b : Box) : Subgroup Rot where
  carrier := {M | (fun x : V => M.1 *ᵥ x) '' b.body = b.body}
  one_mem' := by simp
  mul_mem' {M N} hM hN := by
    simp only [Set.mem_ofPred_eq] at *
    have e : (fun x : V => (M * N).1 *ᵥ x) = (fun x : V => M.1 *ᵥ x) ∘ fun x => N.1 *ᵥ x := by
      funext x
      simp [mulVec_mulVec]
    rw [e, Set.image_comp, hN, hM]
  inv_mem' {M} hM := by
    simp only [Set.mem_ofPred_eq] at *
    conv_lhs => rw [← hM]
    rw [← Set.image_comp]
    have e : (fun x : V => (M⁻¹).1 *ᵥ x) ∘ (fun x : V => M.1 *ᵥ x) = id := by
      funext x
      have k : (M⁻¹).1 * M.1 = 1 := congrArg Subtype.val (inv_mul_cancel M)
      simp [mulVec_mulVec, k]
    rw [e, Set.image_id]

lemma rot_mem {b : Box} {M : Rot} (h : M ∈ rotations b) {x : V} (hx : x ∈ b.body) :
    M.1 *ᵥ x ∈ b.body := by
  have k : (fun x : V => M.1 *ᵥ x) '' b.body = b.body := h
  rw [← k]
  exact ⟨x, hx, rfl⟩

/-- The point of the box that is furthest in the direction of a row of `M` gives a bound. -/
lemma row_bound {b : Box} {M : Rot} (h : M ∈ rotations b) (j : Fin 3) :
    ∑ i, |M.1 j i| * b.len i ≤ b.len j := by
  let x : V := fun i => (SignType.sign (M.1 j i) : ℝ) * (b.len i / 2)
  have hx : x ∈ b.body := by
    intro i
    have p := b.pos i
    have : |(SignType.sign (M.1 j i) : ℝ)| ≤ 1 := by
      rcases SignType.sign (M.1 j i) with _ | _ | _ <;> simp
    rw [abs_mul, abs_of_pos (half_pos p)]
    nlinarith
  have k := (le_abs_self _).trans (rot_mem h hx j)
  have e : (M.1 *ᵥ x) j = (∑ i, |M.1 j i| * b.len i) / 2 := by
    simp only [mulVec, dotProduct, x]
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, self_mul_sign]
    ring
  rw [e] at k
  linarith

lemma column_unit (M : Rot) (i : Fin 3) : ∑ j, M.1 j i ^ 2 = 1 := by
  have k := congrFun (congrFun (tm M) i) i
  simpa [Matrix.mul_apply, sq] using k

lemma row_unit (M : Rot) (j : Fin 3) : ∑ i, M.1 j i ^ 2 = 1 := by
  have k := congrFun (congrFun (mt M) j) j
  simpa [Matrix.mul_apply, sq] using k

/-- If each row sum is at most `l j` and each column has the length `l i`, then the squares of the
row sums leave no room for a product of two different entries of a row. -/
lemma no_products {a : Fin 3 → Fin 3 → ℝ} {l : Fin 3 → ℝ} (a0 : ∀ j i, 0 ≤ a j i)
    (r : ∀ j, a j 0 + a j 1 + a j 2 ≤ l j)
    (c : ∀ i, a 0 i ^ 2 + a 1 i ^ 2 + a 2 i ^ 2 = l i ^ 2) (j i k : Fin 3) (ne : i ≠ k) :
    a j i * a j k = 0 := by
  let m (j : Fin 3) := a j 0 * a j 1 + a j 0 * a j 2 + a j 1 * a j 2
  have p (j i k) : 0 ≤ a j i * a j k := mul_nonneg (a0 j i) (a0 j k)
  have m0 (j) : 0 ≤ m j := add_nonneg (add_nonneg (p _ _ _) (p _ _ _)) (p _ _ _)
  have s (j) : a j 0 ^ 2 + a j 1 ^ 2 + a j 2 ^ 2 + 2 * m j ≤ l j ^ 2 := by
    have := pow_le_pow_left₀ (by linarith [a0 j 0, a0 j 1, a0 j 2]) (r j) 2
    calc _ = (a j 0 + a j 1 + a j 2) ^ 2 := by simp only [m]; ring
      _ ≤ _ := this
  have z (j) : m j = 0 := by
    have := s 0; have := s 1; have := s 2
    have := c 0; have := c 1; have := c 2
    have := m0 0; have := m0 1; have := m0 2
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith
  have zj := z j
  simp only [m] at zj
  have := p j 0 1; have := p j 0 2; have := p j 1 2
  fin_cases i <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ne ⊢ <;>
    first | exact absurd rfl ne | linarith

/-- No row has two entries different from zero. -/
lemma row_single {b : Box} {M : Rot} (h : M ∈ rotations b) (j i k : Fin 3) (ne : i ≠ k) :
    M.1 j i = 0 ∨ M.1 j k = 0 := by
  let a (j i : Fin 3) := |M.1 j i| * b.len i
  have a0 (j i) : 0 ≤ a j i := mul_nonneg (abs_nonneg _) (b.pos i).le
  have z : a j i * a j k = 0 := by
    refine no_products a0 (l := b.len) (fun j => ?_) (fun i => ?_) j i k ne
    · have := row_bound h j
      rwa [Fin.sum_univ_three] at this
    · have := column_unit M i
      rw [Fin.sum_univ_three] at this
      simp only [a, mul_pow, sq_abs]
      rw [← add_mul, ← add_mul, this, one_mul]
  rcases mul_eq_zero.mp z with z | z
  · left; simpa [a, (b.pos i).ne'] using z
  · right; simpa [a, (b.pos k).ne'] using z

lemma mul_normal (M : Matrix (Fin 3) (Fin 3) ℝ) (s : Side) (j : Fin 3) :
    (M *ᵥ normal s) j = M j s.1 * sgn s.2 := by
  simp [normal, mulVec_single]

/-- A rotation that keeps the box carries the direction of each side to that of a side. -/
lemma moves {b : Box} {M : Rot} (h : M ∈ rotations b) (s : Side) :
    ∃ t, M.1 *ᵥ normal s = normal t ∧ b.len s.1 ≤ b.len t.1 := by
  obtain ⟨i, e⟩ := s
  have : ∃ j, M.1 j i ≠ 0 := by
    by_contra k
    push Not at k
    simpa [k] using column_unit M i
  obtain ⟨j, hj⟩ := this
  have row (k) (ne : k ≠ i) : M.1 j k = 0 := (row_single h j k i ne).resolve_right hj
  have one : M.1 j i ^ 2 = 1 := by
    have u := row_unit M j
    rwa [sum_eq_single i (fun k _ ne => by simp [row k ne]) (by simp)] at u
  have pm : M.1 j i = 1 ∨ M.1 j i = -1 := mul_self_eq_one_iff.mp (by rw [← sq]; exact one)
  have col (k) (ne : k ≠ j) : M.1 k i = 0 := by
    have u := column_unit M i
    rw [← add_sum_erase _ _ (mem_univ j), one, add_eq_left] at u
    have v := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (M.1 k i)).mp u k (by simp [ne])
    simpa using v
  have le : b.len i ≤ b.len j := by
    have u := row_bound h j
    have a : |M.1 j i| = 1 := by rcases pm with v | v <;> simp [v]
    rw [sum_eq_single i (fun k _ ne => by simp [row k ne]) (by simp), a, one_mul] at u
    exact u
  rcases pm with v | v
  · refine ⟨(j, e), ?_, le⟩
    funext k
    rw [mul_normal]
    by_cases kj : k = j
    · subst kj; simp [normal, v]
    · simp [normal, kj, col k kj]
  · refine ⟨(j, !e), ?_, le⟩
    funext k
    rw [mul_normal]
    by_cases kj : k = j
    · subst kj; cases e <;> simp [normal, v, sgn]
    · simp [normal, kj, col k kj]

/-- "A rotation that keeps the box carries an edge to an edge of the same length." The edge
length that belongs to a side is that of the edges orthogonal to it. -/
lemma carries {b : Box} {M : Rot} (h : M ∈ rotations b) (s : Side) :
    ∃ t, M.1 *ᵥ normal s = normal t ∧ b.len t.1 = b.len s.1 := by
  obtain ⟨t, ht, le⟩ := moves h s
  obtain ⟨u, hu, le'⟩ := moves ((rotations b).inv_mem h) t
  have k : (M⁻¹).1 * M.1 = 1 := congrArg Subtype.val (inv_mul_cancel M)
  rw [← ht, mulVec_mulVec, k, one_mulVec] at hu
  rw [← normal_inj hu] at le'
  exact ⟨t, ht, le_antisymm le' le⟩

/-- Conversely a rotation that permutes the six directions and keeps the lengths keeps the box.
So the group consists of the signed permutation matrices of determinant one that keep the
edge lengths. -/
lemma mem_rotations (b : Box) (M : Rot) :
    M ∈ rotations b ↔ ∀ s, ∃ t, M.1 *ᵥ normal s = normal t ∧ b.len t.1 = b.len s.1 := by
  refine ⟨carries, fun h => ?_⟩
  choose f hf hl using h
  have inj : Function.Injective f := by
    intro s t e
    apply normal_inj
    apply rot_inj M
    simp only [hf, e]
  have sur := Finite.surjective_of_injective inj
  have key (x : V) : M.1 *ᵥ x ∈ b.body ↔ x ∈ b.body := by
    rw [mem_body, mem_body]
    have e (s : Side) : (M.1 *ᵥ x) ⬝ᵥ normal (f s) = x ⬝ᵥ normal s := by rw [← hf, dot_rot]
    constructor
    · intro k s
      rw [← e, ← hl]
      exact k (f s)
    · intro k t
      obtain ⟨s, rfl⟩ := sur t
      rw [e, hl]
      exact k s
  change (fun x : V => M.1 *ᵥ x) '' b.body = b.body
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key x).mpr hx
  · intro hy
    have e : M.1 *ᵥ (M.1ᵀ *ᵥ y) = y := by rw [mulVec_mulVec, mt, one_mulVec]
    exact ⟨M.1ᵀ *ᵥ y, (key _).mp (by rwa [e]), e⟩

/-! ### The action on the six sides -/

variable {b : Box}

instance : SMul (rotations b) Side := ⟨fun M s => (carries M.2 s).choose⟩

lemma act (M : rotations b) (s : Side) : M.1.1 *ᵥ normal s = normal (M • s) :=
  (carries M.2 s).choose_spec.1

lemma act_len (M : rotations b) (s : Side) : b.len (M • s).1 = b.len s.1 :=
  (carries M.2 s).choose_spec.2

instance : MulAction (rotations b) Side where
  one_smul s := normal_inj (by rw [← act]; simp)
  mul_smul M N s := normal_inj (by rw [← act, ← act, ← act, mulVec_mulVec]; rfl)

/-- The action is the one on the sides as sets of points. -/
theorem image_side (M : rotations b) (s : Side) :
    (fun x : V => M.1.1 *ᵥ x) '' b.side s = b.side (M • s) := by
  have sub (M : rotations b) (s : Side) {x : V} (hx : x ∈ b.side s) :
      M.1.1 *ᵥ x ∈ b.side (M • s) :=
    ⟨rot_mem M.2 hx.1, by rw [← act, dot_rot, act_len]; exact hx.2⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact sub M s hx
  · intro hy
    refine ⟨(M⁻¹).1.1 *ᵥ y, ?_, ?_⟩
    · simpa using sub M⁻¹ _ hy
    · have k : M.1.1 * (M⁻¹).1.1 = 1 :=
        congrArg (fun N : rotations b => N.1.1) (mul_inv_cancel M)
      simp only [mulVec_mulVec, k, one_mulVec]

/-- To exhibit an element of the group it is enough to say where the six sides go. -/
lemma exhibit (M : Matrix (Fin 3) (Fin 3) ℝ) (o : M * Mᵀ = 1) (d : M.det = 1)
    (f : Side → Side) (hf : ∀ s, M *ᵥ normal s = normal (f s))
    (hl : ∀ s, b.len (f s).1 = b.len s.1) : ∃ g : rotations b, ∀ s, g • s = f s := by
  let N : Rot := ⟨M, mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff _ _).mpr o, d⟩⟩
  refine ⟨⟨N, (mem_rotations b N).mpr fun s => ⟨f s, hf s, hl s⟩⟩, fun s => ?_⟩
  apply normal_inj
  rw [← act]
  exact hf s

/-- The half turn about the axis `k` keeps every box. It exchanges the two sides of each
other pair. -/
lemma half (k : Fin 3) :
    ∃ g : rotations b, ∀ s, g • s = if s.1 = k then s else (s.1, !s.2) := by
  apply exhibit (Matrix.diagonal fun i => if i = k then 1 else -1)
  · rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    split <;> norm_num
  · rw [det_diagonal, Fin.prod_univ_three]
    fin_cases k <;> simp
  · rintro ⟨i, e⟩
    funext j
    rw [mulVec_diagonal]
    by_cases ik : i = k <;> by_cases ji : j = i <;> cases e <;> simp_all [normal, sgn]
  · intro s
    split <;> rfl

/-- The quarter turn about the axis `2`, if the edges `0` and `1` are equal. -/
lemma quarter2 (h : b.len 0 = b.len 1) : ∃ g : rotations b, ∀ s, g • s =
    (![(1, s.2), (0, !s.2), (2, s.2)] : Fin 3 → Side) s.1 := by
  apply exhibit !![0, -1, 0; 1, 0, 0; 0, 0, 1]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [det_fin_three]
  · rintro ⟨i, e⟩
    funext j
    rw [mul_normal]
    fin_cases i <;> fin_cases j <;> cases e <;> simp [normal, sgn]
  · rintro ⟨i, e⟩
    fin_cases i <;> simp [h]

/-- The quarter turn about the axis `0`, if the edges `1` and `2` are equal. -/
lemma quarter0 (h : b.len 1 = b.len 2) : ∃ g : rotations b, ∀ s, g • s =
    (![(0, s.2), (2, s.2), (1, !s.2)] : Fin 3 → Side) s.1 := by
  apply exhibit !![1, 0, 0; 0, 0, -1; 0, 1, 0]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [det_fin_three]
  · rintro ⟨i, e⟩
    funext j
    rw [mul_normal]
    fin_cases i <;> fin_cases j <;> cases e <;> simp [normal, sgn]
  · rintro ⟨i, e⟩
    fin_cases i <;> simp [h]

/-- Opposite sides are exchanged by a half turn. -/
lemma opposite (i : Fin 3) (e f : Bool) : ((i, f) : Side) ∈ orbit (rotations b) ((i, e) : Side) := by
  by_cases h : e = f
  · subst h; exact mem_orbit_self _
  · obtain ⟨g, hg⟩ := half (b := b) (i + 1)
    refine ⟨g, ?_⟩
    change g • ((i, e) : Side) = _
    have : i ≠ i + 1 := by fin_cases i <;> decide
    rw [hg, ite_eq_right this]
    cases e <;> cases f <;> simp_all

lemma orbit_len {s t : Side} (h : t ∈ orbit (rotations b) s) : b.len t.1 = b.len s.1 := by
  obtain ⟨g, rfl⟩ := h
  exact act_len g s

/-- Step 1. Three different edge lengths: the orbits are the pairs of opposite sides. -/
theorem orbits_different (h : Function.Injective b.len) (s t : Side) :
    t ∈ orbit (rotations b) s ↔ t.1 = s.1 := by
  refine ⟨fun k => h (orbit_len k), fun k => ?_⟩
  obtain ⟨i, e⟩ := s
  obtain ⟨j, f⟩ := t
  obtain rfl : j = i := k
  exact opposite j e f

/-- Step 2. A square base and a different height: the orbits are the two squares and the four
other sides. -/
theorem orbits_square (h : b.len 0 = b.len 1) (ne : b.len 2 ≠ b.len 0) (s t : Side) :
    t ∈ orbit (rotations b) s ↔ (t.1 = 2 ↔ s.1 = 2) := by
  constructor
  · intro k
    have l := orbit_len k
    obtain ⟨i, e⟩ := s
    obtain ⟨j, f⟩ := t
    fin_cases i <;> fin_cases j <;> simp_all
  · obtain ⟨g, hg⟩ := quarter2 h
    have up (e : Bool) : ((1, e) : Side) ∈ orbit (rotations b) ((0, e) : Side) := ⟨g, hg _⟩
    have a (e f : Bool) : ((1, f) : Side) ∈ orbit (rotations b) ((0, e) : Side) :=
      (orbit_eq_iff.mpr (up e)) ▸ opposite 1 e f
    have a' (e f : Bool) : ((0, f) : Side) ∈ orbit (rotations b) ((1, e) : Side) :=
      mem_orbit_symm.mp (a f e)
    obtain ⟨i, e⟩ := s
    obtain ⟨j, f⟩ := t
    intro k
    fin_cases i <;> fin_cases j <;> simp at k
    · exact opposite 0 e f
    · exact a e f
    · exact a' e f
    · exact opposite 1 e f
    · exact opposite 2 e f

/-- Step 3. The action has one orbit only for the cube. -/
theorem transitive_iff : IsPretransitive (rotations b) Side ↔ ∀ i j, b.len i = b.len j := by
  constructor
  · intro h i j
    exact orbit_len (exists_smul_eq (rotations b) ((j, true) : Side) (i, true))
  · intro h
    obtain ⟨g, hg⟩ := quarter2 (b := b) (h 0 1)
    obtain ⟨k, hk⟩ := quarter0 (b := b) (h 1 2)
    have a (e) : ((1, e) : Side) ∈ orbit (rotations b) ((0, e) : Side) := ⟨g, hg _⟩
    have c (e) : ((2, e) : Side) ∈ orbit (rotations b) ((1, e) : Side) := ⟨k, hk _⟩
    have all (s : Side) : orbit (rotations b) s = orbit (rotations b) ((0, true) : Side) := by
      obtain ⟨i, e⟩ := s
      have z : orbit (rotations b) ((0, e) : Side) = orbit (rotations b) ((0, true) : Side) :=
        orbit_eq_iff.mpr (opposite 0 true e)
      fin_cases i
      · exact z
      · exact (orbit_eq_iff.mpr (a e)).trans z
      · exact ((orbit_eq_iff.mpr (c e)).trans (orbit_eq_iff.mpr (a e))).trans z
    refine ⟨fun s t => ?_⟩
    have : t ∈ orbit (rotations b) s := orbit_eq_iff.mp ((all t).trans (all s).symm)
    exact this

lemma sum_sides (w : Side → ℝ) : ∑ s, w s =
    w (0, true) + w (0, false) + (w (1, true) + w (1, false)) + (w (2, true) + w (2, false)) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_three]

/-- Part (a): opposite sides have the same chance, and nothing more is known. -/
theorem part_different (h : Function.Injective b.len) :
    (∀ p : Law Side, Invariant (rotations b) p → ∃ q : Fin 3 → ℝ,
      (∀ i, 0 ≤ q i) ∧ q 0 + q 1 + q 2 = 1 / 2 ∧ ∀ s, p.w s = q s.1) ∧
    ∀ q : Fin 3 → ℝ, (∀ i, 0 ≤ q i) → q 0 + q 1 + q 2 = 1 / 2 →
      ∃ p : Law Side, Invariant (rotations b) p ∧ ∀ s, p.w s = q s.1 := by
  constructor
  · intro p hp
    have c := (constant_on_orbits _ p).mp hp
    have k (s : Side) : p.w s = p.w (s.1, true) := c _ _ ((orbits_different h _ _).mpr rfl)
    refine ⟨fun i => p.w (i, true), fun i => p.pos _, ?_, k⟩
    have t := p.total
    rw [sum_sides, k (0, false), k (1, false), k (2, false)] at t
    simp only at t ⊢
    linarith
  · intro q pos total
    refine ⟨⟨fun s => q s.1, fun s => pos _, by rw [sum_sides]; simp only; linarith⟩, ?_,
      fun _ => rfl⟩
    rw [constant_on_orbits]
    intro s t k
    simp only [(orbits_different h s t).mp k]

/-- Part (b): each square has the chance `x` and each other side the chance `y`. -/
theorem part_square (h : b.len 0 = b.len 1) (ne : b.len 2 ≠ b.len 0) :
    (∀ p : Law Side, Invariant (rotations b) p → ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      2 * x + 4 * y = 1 ∧ ∀ s, p.w s = if s.1 = 2 then x else y) ∧
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x + 4 * y = 1 →
      ∃ p : Law Side, Invariant (rotations b) p ∧ ∀ s, p.w s = if s.1 = 2 then x else y := by
  constructor
  · intro p hp
    have c := (constant_on_orbits _ p).mp hp
    have k (s : Side) : p.w s = if s.1 = 2 then p.w (2, true) else p.w (0, true) := by
      split
      · next e => exact c _ _ ((orbits_square h ne _ _).mpr (by simp [e]))
      · next e => exact c _ _ ((orbits_square h ne _ _).mpr (by simp [e]))
    refine ⟨p.w (2, true), p.w (0, true), p.pos _, p.pos _, ?_, k⟩
    have t := p.total
    rw [sum_sides, k (0, false), k (1, false), k (2, false), k (1, true)] at t
    simp at t
    linarith
  · intro x y hx hy total
    refine ⟨⟨fun s => if s.1 = 2 then x else y, fun s => ?_, ?_⟩, ?_, fun _ => rfl⟩
    · split <;> assumption
    · rw [sum_sides]
      simp
      linarith
    · rw [constant_on_orbits]
      intro s t k
      simp only [(orbits_square h ne s t).mp k]

/-- Part (c): the chances are determined only for the cube, and then they are `1/6`. -/
theorem part_cube : ((∃! p : Law Side, Invariant (rotations b) p) ↔ ∀ i j, b.len i = b.len j) ∧
    ((∀ i j, b.len i = b.len j) → ∀ p : Law Side, Invariant (rotations b) p →
      ∀ s, p.w s = 1 / 6) := by
  refine ⟨part_b.1.trans transitive_iff, fun h p hp s => ?_⟩
  have := transitive_iff.mpr h
  rw [equal_weights hp s]
  norm_num

/-- Step 4: the symmetries are the same for each height other than the side of the square. -/
theorem same_group {b c : Box} (hb : b.len 0 = b.len 1) (nb : b.len 2 ≠ b.len 0)
    (hc : c.len 0 = c.len 1) (nc : c.len 2 ≠ c.len 0) : rotations b = rotations c := by
  have len (b : Box) (h : b.len 0 = b.len 1) (n : b.len 2 ≠ b.len 0) (i j : Fin 3) :
      b.len i = b.len j ↔ (i = 2 ↔ j = 2) := by
    have n' := n.symm
    have n1 : b.len 2 ≠ b.len 1 := h ▸ n
    have n1' := n1.symm
    fin_cases i <;> fin_cases j <;> simp [h, n1, n1']
  ext M
  rw [mem_rotations, mem_rotations]
  simp only [len b hb nb, len c hc nc]

/-- x.prob.chance.box.solution. Parts (a), (b), (c), and for (d): the group does not depend on the
height, the equal chances are invariant, and so are other ones. -/
theorem box :
    (∀ b : Box, Function.Injective b.len →
      (∀ s t : Side, t ∈ orbit (rotations b) s ↔ t.1 = s.1) ∧
      (∀ p : Law Side, Invariant (rotations b) p → ∃ q : Fin 3 → ℝ,
        (∀ i, 0 ≤ q i) ∧ q 0 + q 1 + q 2 = 1 / 2 ∧ ∀ s, p.w s = q s.1) ∧
      ∀ q : Fin 3 → ℝ, (∀ i, 0 ≤ q i) → q 0 + q 1 + q 2 = 1 / 2 →
        ∃ p : Law Side, Invariant (rotations b) p ∧ ∀ s, p.w s = q s.1) ∧
    (∀ b : Box, b.len 0 = b.len 1 → b.len 2 ≠ b.len 0 →
      (∀ s t : Side, t ∈ orbit (rotations b) s ↔ (t.1 = 2 ↔ s.1 = 2)) ∧
      (∀ p : Law Side, Invariant (rotations b) p → ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        2 * x + 4 * y = 1 ∧ ∀ s, p.w s = if s.1 = 2 then x else y) ∧
      ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x + 4 * y = 1 →
        ∃ p : Law Side, Invariant (rotations b) p ∧ ∀ s, p.w s = if s.1 = 2 then x else y) ∧
    (∀ b : Box, ((∃! p : Law Side, Invariant (rotations b) p) ↔ ∀ i j, b.len i = b.len j) ∧
      ((∀ i j, b.len i = b.len j) → ∀ p : Law Side, Invariant (rotations b) p →
        ∀ s, p.w s = 1 / 6)) ∧
    (∀ b c : Box, b.len 0 = b.len 1 → b.len 2 ≠ b.len 0 → c.len 0 = c.len 1 →
      c.len 2 ≠ c.len 0 → rotations b = rotations c) ∧
    (∀ b : Box, b.len 0 = b.len 1 → b.len 2 ≠ b.len 0 →
      Invariant (rotations b) (uniform Side) ∧
      ∃ p : Law Side, Invariant (rotations b) p ∧ ¬ ∀ s, p.w s = 1 / 6) := by
  refine ⟨fun b h => ⟨orbits_different h, part_different h⟩,
    fun b h ne => ⟨orbits_square h ne, part_square h ne⟩, fun b => part_cube,
    fun b c hb nb hc nc => same_group hb nb hc nc, fun b h ne => ⟨uniform_invariant, ?_⟩⟩
  obtain ⟨p, hp, k⟩ := (part_square h ne).2 (1 / 2) 0 (by norm_num) le_rfl (by norm_num)
  refine ⟨p, hp, fun all => ?_⟩
  have := all (2, true)
  rw [k] at this
  norm_num at this

end Arche.Lessons.Next.N12Chance.Box
