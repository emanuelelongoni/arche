import Mathlib

/-!
Certificates for the claims of the essay `docs/proposals/narrative/pages/fibres.md`
(claims in `docs/proposals/narrative/mathematics/fibres.yaml`).

The cube is `[-1, 1]³` in space with its three coordinate axes: `e 0` points to the right, `e 1` to
the back and `e 2` upwards. A rotation of the cube is a signed permutation matrix of determinant 1,
and it moves a point `v` to `A *ᵥ v`. A face is named by its midpoint, one of the `±e i`, a corner by
itself, and an edge by its midpoint.
(TauCeti's `cubeRotationGroup` is the same subgroup of `SL(3, ℤ)`; it is not imported because that
module is not compiled here.)
-/

namespace Arche.Developments.Levels.Fibres

open Matrix Equiv Pointwise

/-- The matrix that sends the `j`-th unit vector to `s j` times the `σ j`-th one. -/
def signedPerm (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => if i = σ j then (s j : ℤ) else 0

/-- The 24 matrices, written out; used only for computing. -/
private def table : Fin 24 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![
    !![1, 0, 0; 0, 1, 0; 0, 0, 1],
    !![1, 0, 0; 0, -1, 0; 0, 0, -1],
    !![-1, 0, 0; 0, 1, 0; 0, 0, -1],
    !![-1, 0, 0; 0, -1, 0; 0, 0, 1],
    !![1, 0, 0; 0, 0, -1; 0, 1, 0],
    !![1, 0, 0; 0, 0, 1; 0, -1, 0],
    !![-1, 0, 0; 0, 0, 1; 0, 1, 0],
    !![-1, 0, 0; 0, 0, -1; 0, -1, 0],
    !![0, 1, 0; 1, 0, 0; 0, 0, -1],
    !![0, -1, 0; 1, 0, 0; 0, 0, 1],
    !![0, 1, 0; -1, 0, 0; 0, 0, 1],
    !![0, -1, 0; -1, 0, 0; 0, 0, -1],
    !![0, 0, 1; 1, 0, 0; 0, 1, 0],
    !![0, 0, -1; 1, 0, 0; 0, -1, 0],
    !![0, 0, -1; -1, 0, 0; 0, 1, 0],
    !![0, 0, 1; -1, 0, 0; 0, -1, 0],
    !![0, 1, 0; 0, 0, 1; 1, 0, 0],
    !![0, -1, 0; 0, 0, -1; 1, 0, 0],
    !![0, 1, 0; 0, 0, -1; -1, 0, 0],
    !![0, -1, 0; 0, 0, 1; -1, 0, 0],
    !![0, 0, -1; 0, 1, 0; 1, 0, 0],
    !![0, 0, 1; 0, -1, 0; 1, 0, 0],
    !![0, 0, 1; 0, 1, 0; -1, 0, 0],
    !![0, 0, -1; 0, -1, 0; -1, 0, 0]]

private lemma table_signed : ∀ i, ∃ σ s, table i = signedPerm σ s := by decide +kernel

private lemma table_det (i : Fin 24) : (table i).det = 1 := by
  rw [det_fin_three]; revert i; decide +kernel

private lemma table_all (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) (h : (signedPerm σ s).det = 1) :
    ∃ i, signedPerm σ s = table i := by
  rw [det_fin_three] at h; revert σ s; decide +kernel

private lemma table_inj : ∀ i j, table i = table j → i = j := by decide +kernel

private lemma table_mul : ∀ i j, ∃ k, table i * table j = table k := by decide +kernel

private lemma table_inv : ∀ i, ∃ k, table k * table i = 1 := by decide +kernel

private lemma table_one : ∃ k, 1 = table k := by decide +kernel

private lemma signed_iff (A : SpecialLinearGroup (Fin 3) ℤ) :
    (∃ σ s, A.1 = signedPerm σ s) ↔ ∃ i, A.1 = table i := by
  constructor
  · rintro ⟨σ, s, h⟩
    obtain ⟨i, hi⟩ := table_all σ s (h ▸ A.2)
    exact ⟨i, h.trans hi⟩
  · rintro ⟨i, h⟩
    obtain ⟨σ, s, hs⟩ := table_signed i
    exact ⟨σ, s, h.trans hs⟩

/-- The rotation group of the cube: the signed permutation matrices of determinant 1. -/
def R : Subgroup (SpecialLinearGroup (Fin 3) ℤ) where
  carrier := {A | ∃ σ s, A.1 = signedPerm σ s}
  one_mem' := (signed_iff 1).mpr table_one
  mul_mem' {A B} hA hB := by
    obtain ⟨i, hi⟩ := (signed_iff A).mp hA
    obtain ⟨j, hj⟩ := (signed_iff B).mp hB
    obtain ⟨k, hk⟩ := table_mul i j
    exact (signed_iff _).mpr ⟨k, by rw [← hk, ← hi, ← hj]; rfl⟩
  inv_mem' {A} hA := by
    obtain ⟨i, hi⟩ := (signed_iff A).mp hA
    obtain ⟨k, hk⟩ := table_inv i
    refine (signed_iff _).mpr ⟨k, ?_⟩
    let B : SpecialLinearGroup (Fin 3) ℤ := ⟨table k, table_det k⟩
    have h : B * A = 1 := Subtype.ext (by rw [← hi] at hk; exact hk)
    rw [← eq_inv_of_mul_eq_one_left h]

private def rot (i : Fin 24) : R := ⟨⟨table i, table_det i⟩, (signed_iff _).mpr ⟨i, rfl⟩⟩

private lemma rot_bij : Function.Bijective rot :=
  ⟨fun i j h => table_inj i j (congrArg (fun A : R => A.1.1) h), fun A => by
    obtain ⟨i, hi⟩ := (signed_iff A.1).mp A.2
    exact ⟨i, Subtype.ext (Subtype.ext hi.symm)⟩⟩

instance : Fintype R := Fintype.ofBijective rot rot_bij

/-- Where the rotation `A` carries the point `v`. -/
def turn (A : R) (v : Fin 3 → ℤ) : Fin 3 → ℤ := A.1.1 *ᵥ v

/-- The points with coordinates in `{-1, 0, 1}` of which exactly `n` are not zero. -/
def cells (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => ({-1, 0, 1} : Finset ℤ)).filter
    fun v => (Finset.univ.filter fun i => v i ≠ 0).card = n

/-- The midpoints of the six faces. -/
abbrev faces := cells 1

/-- The midpoints of the twelve edges. -/
abbrev edges := cells 2

/-- The eight corners. -/
abbrev corners := cells 3

/-- The unit vector along the `i`-th axis. -/
def e (i : Fin 3) : Fin 3 → ℤ := fun j => if j = i then 1 else 0

lemma turn_one (v : Fin 3 → ℤ) : turn 1 v = v := one_mulVec v

lemma turn_mul (A B : R) (v : Fin 3 → ℤ) : turn (A * B) v = turn A (turn B v) :=
  (mulVec_mulVec v A.1.1 B.1.1).symm

lemma turn_neg (A : R) (v : Fin 3 → ℤ) : turn A (-v) = -turn A v := mulVec_neg v A.1.1

lemma turn_inv (A : R) {v w : Fin 3 → ℤ} (h : turn A v = w) : turn A⁻¹ w = v := by
  rw [← h, ← turn_mul, inv_mul_cancel, turn_one]

/-- The rotations about the axis through `v`: those that leave `v` where it is. -/
def about (v : Fin 3 → ℤ) : Subgroup R where
  carrier := {A | turn A v = v}
  one_mem' := turn_one v
  mul_mem' {A B} hA hB := by
    change turn (A * B) v = v
    rw [turn_mul, show turn B v = v from hB]; exact hA
  inv_mem' {A} hA := turn_inv A hA

/-- The rotations that send the axis through `v` to itself, perhaps upside down. -/
def axis (v : Fin 3 → ℤ) : Subgroup R where
  carrier := {A | turn A v = v ∨ turn A v = -v}
  one_mem' := Or.inl (turn_one v)
  mul_mem' {A B} hA hB := by
    change turn (A * B) v = v ∨ turn (A * B) v = -v
    rw [turn_mul]
    rcases hB with hB | hB <;> rcases hA with hA | hA <;> simp [hA, hB, turn_neg]
  inv_mem' {A} hA := by
    rcases hA with hA | hA
    · exact Or.inl (turn_inv A hA)
    · refine Or.inr (turn_inv A ?_)
      rw [turn_neg, hA, neg_neg]

instance (v : Fin 3 → ℤ) : DecidablePred (· ∈ about v) := fun A =>
  inferInstanceAs (Decidable (turn A v = v))

instance (v : Fin 3 → ℤ) : DecidablePred (· ∈ axis v) := fun A =>
  inferInstanceAs (Decidable (turn A v = v ∨ turn A v = -v))

private lemma card_sub (S : Subgroup R) [DecidablePred (· ∈ S)] :
    Nat.card S = (Finset.univ.filter (· ∈ S)).card := by
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]

private lemma card_about_corner (d : Fin 3 → ℤ) (hd : d ∈ corners) : Nat.card (about d) = 3 := by
  rw [card_sub]; revert d; decide +kernel

private lemma card_about_up : Nat.card (about (e 2)) = 4 := by
  rw [card_sub]; decide +kernel

private lemma card_axis (i : Fin 3) : Nat.card (axis (e i)) = 8 := by
  rw [card_sub]; revert i; decide +kernel

private lemma card_R : Nat.card R = 24 := by
  rw [Nat.card_eq_fintype_card]; decide +kernel

/-- The opening of the essay: `R` consists of the signed permutation matrices of determinant 1 and
has 24 elements. It permutes the 6 faces, the 8 corners and the 12 edges, each transitively, and the
rotations that bring a given face (corner, edge) `v` to a given place `w` number 4 (3, 2). -/
theorem m1 :
    (∀ A : SpecialLinearGroup (Fin 3) ℤ, A ∈ R ↔ ∃ σ s, A.1 = signedPerm σ s) ∧
    Nat.card R = 24 ∧
    faces.card = 6 ∧ corners.card = 8 ∧ edges.card = 12 ∧
    (∀ n, n = 1 ∨ n = 2 ∨ n = 3 → (∀ A : R, ∀ v ∈ cells n, turn A v ∈ cells n) ∧
      ∀ v ∈ cells n, ∀ w ∈ cells n, ∃ A : R, turn A v = w) ∧
    (∀ v ∈ faces, ∀ w ∈ faces, Nat.card {A : R // turn A v = w} = 4) ∧
    (∀ v ∈ corners, ∀ w ∈ corners, Nat.card {A : R // turn A v = w} = 3) ∧
    (∀ v ∈ edges, ∀ w ∈ edges, Nat.card {A : R // turn A v = w} = 2) := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun _ => Iff.rfl, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  rintro n (rfl | rfl | rfl) <;> exact ⟨by decide +kernel, by decide +kernel⟩

/-- The passage "Two axes", first paragraph, for each long diagonal (through a corner `d`): there are
4 rotations about the upright axis and 3 about the diagonal, the products `u * a` of the ones with
the others are pairwise different, they are 12, and they are not the elements of a subgroup. -/
theorem m2 (d : Fin 3 → ℤ) (hd : d ∈ corners) :
    Nat.card (about (e 2)) = 4 ∧ Nat.card (about d) = 3 ∧
    (∀ u ∈ about (e 2), ∀ a ∈ about d, ∀ u' ∈ about (e 2), ∀ a' ∈ about d,
      u * a = u' * a' → u = u' ∧ a = a') ∧
    {x : R | ∃ u ∈ about (e 2), ∃ a ∈ about d, u * a = x}.ncard = 12 ∧
    ¬ ∃ S : Subgroup R, (S : Set R) = {x : R | ∃ u ∈ about (e 2), ∃ a ∈ about d, u * a = x} := by
  have hdis : ∀ x : R, x ∈ about (e 2) → x ∈ about d → x = 1 := by
    revert d; decide +kernel
  have hinj : ∀ u ∈ about (e 2), ∀ a ∈ about d, ∀ u' ∈ about (e 2), ∀ a' ∈ about d,
      u * a = u' * a' → u = u' ∧ a = a' := by
    intro u hu a ha u' hu' a' ha' h
    have h1 : u'⁻¹ * u = a' * a⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h, mul_inv_cancel_right]
    have h2 := hdis (u'⁻¹ * u) (mul_mem (inv_mem hu') hu) (h1 ▸ mul_mem ha' (inv_mem ha))
    have h3 : u = u' := (inv_mul_eq_one.mp h2).symm
    exact ⟨h3, by rw [h3] at h; exact mul_left_cancel h⟩
  refine ⟨card_about_up, card_about_corner d hd, hinj, ?_, ?_⟩
  · have hs : {x : R | ∃ u ∈ about (e 2), ∃ a ∈ about d, u * a = x} =
        (fun p : R × R => p.1 * p.2) '' ((about (e 2) : Set R) ×ˢ (about d : Set R)) := by
      ext x
      constructor
      · rintro ⟨u, hu, a, ha, rfl⟩
        exact ⟨(u, a), ⟨hu, ha⟩, rfl⟩
      · rintro ⟨⟨u, a⟩, ⟨hu, ha⟩, rfl⟩
        exact ⟨u, hu, a, ha, rfl⟩
    rw [hs, Set.InjOn.ncard_image, Set.ncard_prod, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    · exact (congrArg₂ (· * ·) card_about_up (card_about_corner d hd)).trans (by norm_num)
    · rintro ⟨u, a⟩ ⟨hu, ha⟩ ⟨u', a'⟩ ⟨hu', ha'⟩ h
      obtain ⟨h1, h2⟩ := hinj u hu a ha u' hu' a' ha' h
      exact Prod.ext h1 h2
  · rintro ⟨S, hS⟩
    have key : ∃ a : R, a ∈ about d ∧ ∃ u : R, u ∈ about (e 2) ∧
        ∀ u' : R, u' ∈ about (e 2) → ∀ a' : R, a' ∈ about d → u' * a' ≠ a * u := by
      clear hS hinj hdis
      revert d; decide +kernel
    obtain ⟨a, ha, u, hu, hne⟩ := key
    have hmem : ∀ x, x ∈ S ↔ ∃ u ∈ about (e 2), ∃ a ∈ about d, u * a = x :=
      fun x => Set.ext_iff.mp hS x
    have haS : a ∈ S := (hmem a).mpr ⟨1, one_mem _, a, ha, one_mul a⟩
    have huS : u ∈ S := (hmem u).mpr ⟨u, hu, 1, one_mem _, mul_one u⟩
    obtain ⟨u', hu', a', ha', h⟩ := (hmem _).mp (mul_mem haS huS)
    exact hne u' hu' a' ha' h

/-- The passage "Two axes", second paragraph. `axis (e 2)` is `K` (the upright axis goes to itself)
and `axis (e 0)` is `H` (the axis from left to right goes to itself). Each has 8 elements; their
intersection has 4, which are the rotations that send each of the three axes to itself, and also the
identity and the three half turns (rotations about an axis `e i`, not the identity, with square 1).
There are 16 products, and each product `k * h` is written as such a product in exactly 4 ways,
namely as `(k * x⁻¹) * (x * h)` with `x` in the intersection. -/
theorem m3 :
    Nat.card (axis (e 2)) = 8 ∧ Nat.card (axis (e 0)) = 8 ∧
    Nat.card (axis (e 2) ⊓ axis (e 0) : Subgroup R) = 4 ∧
    (∀ x : R, x ∈ axis (e 2) ⊓ axis (e 0) ↔ ∀ i, turn x (e i) = e i ∨ turn x (e i) = -e i) ∧
    (∀ x : R, x ∈ axis (e 2) ⊓ axis (e 0) ↔
      x = 1 ∨ ∃ i, x ∈ about (e i) ∧ x ≠ 1 ∧ x * x = 1) ∧
    (∀ i, ∃! x : R, x ∈ about (e i) ∧ x ≠ 1 ∧ x * x = 1) ∧
    {g : R | ∃ k ∈ axis (e 2), ∃ h ∈ axis (e 0), k * h = g}.ncard = 16 ∧
    ∀ k ∈ axis (e 2), ∀ h ∈ axis (e 0),
      {p : R × R | p.1 ∈ axis (e 2) ∧ p.2 ∈ axis (e 0) ∧ p.1 * p.2 = k * h} =
        (fun x : R => (k * x⁻¹, x * h)) '' (axis (e 2) ⊓ axis (e 0) : Subgroup R) ∧
      {p : R × R | p.1 ∈ axis (e 2) ∧ p.2 ∈ axis (e 0) ∧ p.1 * p.2 = k * h}.ncard = 4 := by
  have h4 : Nat.card (axis (e 2) ⊓ axis (e 0) : Subgroup R) = 4 := by
    change Nat.card {x : R // x ∈ axis (e 2) ∧ x ∈ axis (e 0)} = 4
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  have hhalf : ∀ i, ∃ x : R, (x ∈ about (e i) ∧ x ≠ 1 ∧ x * x = 1) ∧
      ∀ y : R, (y ∈ about (e i) ∧ y ≠ 1 ∧ y * y = 1) → y = x := by decide +kernel
  refine ⟨card_axis 2, card_axis 0, h4, ?_, ?_, hhalf, ?_, ?_⟩
  · simp only [Subgroup.mem_inf]; decide +kernel
  · simp only [Subgroup.mem_inf]; decide +kernel
  · rw [← Nat.card_coe_set_eq]
    change Nat.card {g : R // ∃ k ∈ axis (e 2), ∃ h ∈ axis (e 0), k * h = g} = 16
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    decide +kernel
  · intro k hk h hh
    have hset : {p : R × R | p.1 ∈ axis (e 2) ∧ p.2 ∈ axis (e 0) ∧ p.1 * p.2 = k * h} =
        (fun x : R => (k * x⁻¹, x * h)) '' (axis (e 2) ⊓ axis (e 0) : Subgroup R) := by
      ext ⟨a, b⟩
      constructor
      · rintro ⟨ha, hb, hab⟩
        have hab : a * b = k * h := hab
        have e1 : a⁻¹ * k = b * h⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hab, mul_inv_cancel_right]
        refine ⟨a⁻¹ * k, ⟨(axis (e 2)).mul_mem ((axis (e 2)).inv_mem ha) hk, ?_⟩, Prod.ext ?_ ?_⟩
        · rw [e1]; exact (axis (e 0)).mul_mem hb ((axis (e 0)).inv_mem hh)
        · change k * (a⁻¹ * k)⁻¹ = a
          group
        · change a⁻¹ * k * h = b
          rw [e1, inv_mul_cancel_right]
      · rintro ⟨x, ⟨hx1, hx2⟩, hx⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hx
        refine ⟨(axis (e 2)).mul_mem hk ((axis (e 2)).inv_mem hx1),
          (axis (e 0)).mul_mem hx2 hh, ?_⟩
        change k * x⁻¹ * (x * h) = k * h
        group
    refine ⟨hset, ?_⟩
    rw [hset, Set.ncard_image_of_injective, ← Nat.card_coe_set_eq]
    · exact h4
    · intro x y hxy
      exact mul_right_cancel (congrArg Prod.snd hxy)

/-- The passage "Two axes", third paragraph, for each long diagonal (through a corner `d`): every
rotation is `k * a` in exactly one way, and `a * k` in exactly one way, with `k` sending the upright
axis to itself and `a` a rotation about the diagonal. -/
theorem m4 (d : Fin 3 → ℤ) (hd : d ∈ corners) (g : R) :
    (∃! p : axis (e 2) × about d, (p.1 : R) * p.2 = g) ∧
    (∃! p : about d × axis (e 2), (p.1 : R) * p.2 = g) := by
  have h : Subgroup.IsComplement' (axis (e 2)) (about d) := by
    refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
    · rw [card_axis, card_about_corner d hd, card_R]
    · rw [Subgroup.disjoint_def]
      intro x
      revert d x; decide +kernel
  exact ⟨Subgroup.IsComplement.existsUnique h g, Subgroup.IsComplement.existsUnique h.symm g⟩

/-- The half turn about the upright axis. -/
def halfTurn : R :=
  ⟨⟨!![-1, 0, 0; 0, -1, 0; 0, 0, 1], by rw [det_fin_three]; decide⟩, 1, ![-1, -1, 1], by
    decide +kernel⟩

/-- The identity and the half turn about the upright axis. -/
def T : Subgroup R where
  carrier := {1, halfTurn}
  one_mem' := Or.inl rfl
  mul_mem' {A B} hA hB := by
    have h : halfTurn * halfTurn = 1 := by decide +kernel
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;> simp [h]
  inv_mem' {A} hA := by
    have h : halfTurn⁻¹ = halfTurn := inv_eq_of_mul_eq_one_left (by decide +kernel)
    rcases hA with rfl | rfl <;> simp [h]

/-- The passage "A place to count from": for each long diagonal (through a corner `d`) the rotations
that send it to itself are 6, and for each face exactly one of them brings that face to the top.
And for `T`, the identity and the half turn about the upright axis, no subgroup of `R` contains
exactly one element of each left coset of `T`. -/
theorem m5 :
    (∀ d ∈ corners, Nat.card (axis d) = 6 ∧
      ∀ f ∈ faces, ∃! A : R, A ∈ axis d ∧ turn A f = e 2) ∧
    ((T : Set R) = {1, halfTurn} ∧ halfTurn ∈ about (e 2) ∧ halfTurn ≠ 1 ∧
      halfTurn * halfTurn = 1) ∧
    ¬ ∃ S : Subgroup R, ∀ g : R, ∃! s : R, s ∈ S ∧ s ∈ g • (T : Set R) := by
  have hne : halfTurn ≠ 1 := by decide +kernel
  refine ⟨?_, ⟨rfl, by decide +kernel, hne, by decide +kernel⟩, ?_⟩
  · have key : ∀ d ∈ corners, ∀ f ∈ faces, ∃ A : R, (A ∈ axis d ∧ turn A f = e 2) ∧
        ∀ B : R, (B ∈ axis d ∧ turn B f = e 2) → B = A := by decide +kernel
    refine fun d hd => ⟨?_, key d hd⟩
    rw [card_sub]; revert d; decide +kernel
  · rintro ⟨S, hS⟩
    -- `S` would have index 2, so it would contain the square of a quarter turn, the half turn
    have hc : Subgroup.IsComplement' S T := by
      constructor
      · rintro ⟨s, t⟩ ⟨s', t'⟩ h
        have h : (s : R) * t = s' * t' := h
        obtain ⟨_, _, hu⟩ := hS ((s : R) * t)
        have h1 := hu s ⟨s.2, Set.mem_smul_set_iff_inv_smul_mem.mpr (by
          change ((s : R) * t)⁻¹ * s ∈ T
          rw [_root_.mul_inv_rev, inv_mul_cancel_right]; exact inv_mem t.2)⟩
        have h2 := hu s' ⟨s'.2, Set.mem_smul_set_iff_inv_smul_mem.mpr (by
          change ((s : R) * t)⁻¹ * s' ∈ T
          rw [h, _root_.mul_inv_rev, inv_mul_cancel_right]; exact inv_mem t'.2)⟩
        have h3 : (s : R) = s' := h1.trans h2.symm
        exact Prod.ext (Subtype.ext h3) (Subtype.ext (by rw [h3] at h; exact mul_left_cancel h))
      · intro g
        obtain ⟨s, ⟨hs, hg⟩, _⟩ := hS g
        have hg : g⁻¹ * s ∈ T := Set.mem_smul_set_iff_inv_smul_mem.mp hg
        refine ⟨(⟨s, hs⟩, ⟨_, inv_mem hg⟩), ?_⟩
        change s * (g⁻¹ * s)⁻¹ = g
        group
    have hT : Nat.card T = 2 := by
      change Nat.card ({1, halfTurn} : Set R) = 2
      rw [Nat.card_coe_set_eq, Set.ncard_pair hne.symm]
    have hi : S.index = 2 := by
      have h1 := hc.card_mul_card
      have h2 := S.card_mul_index
      rw [← h1, hT] at h2
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h2
    have hq : ∃ q : R, q * q = halfTurn := by decide +kernel
    obtain ⟨q, hq⟩ := hq
    have hmem : halfTurn ∈ S := hq ▸ Subgroup.mul_self_mem_of_index_two hi q
    obtain ⟨_, _, hu⟩ := hS 1
    have h1 := hu 1 ⟨one_mem S, by rw [one_smul]; exact T.one_mem⟩
    have h2 := hu halfTurn ⟨hmem, by rw [one_smul]; exact Or.inr rfl⟩
    exact hne (h2.trans h1.symm)

/-- The passage "Around it": the faces can be painted in two colours in 64 ways, and 24 does not
divide 64. -/
theorem m6 : Nat.card (faces → Bool) = 64 ∧ ¬ 24 ∣ 64 := by
  refine ⟨?_, by norm_num⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool,
    show faces.card = 6 from by decide +kernel]
  norm_num

end Arche.Developments.Levels.Fibres

#print axioms Arche.Developments.Levels.Fibres.m1
#print axioms Arche.Developments.Levels.Fibres.m2
#print axioms Arche.Developments.Levels.Fibres.m3
#print axioms Arche.Developments.Levels.Fibres.m4
#print axioms Arche.Developments.Levels.Fibres.m5
#print axioms Arche.Developments.Levels.Fibres.m6
