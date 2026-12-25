import Mathlib

/-! Certificates for the fixed drills of `grp.cosets.normal-subgroup`. The things `1, 2, 3, …` that a
permutation moves are `0, 1, 2, …` here. In a product the right factor is made first. -/

set_option autoImplicit false

namespace Arche.Drills.Items.NormalSubgroup

/-- The set `gHg⁻¹` of all `ghg⁻¹` with `h` in `H`. -/
def conj {G : Type*} [Group G] (g : G) (H : Subgroup G) : Set G := (fun h => g * h * g⁻¹) '' H

/-- `gHg⁻¹` has as many elements as `H`. -/
theorem card_conj {G : Type*} [Group G] (g : G) (H : Subgroup G) :
    Nat.card (conj g H) = Nat.card H :=
  Nat.card_image_of_injective (fun a b h => by simpa using h) _

/-! ### The square tile -/

/-- The moves that bring a square tile back to its place, as permutations of its corners. The corners
are `0` near left, `1` near right, `2` far right, `3` far left. The moves are the permutations that
keep opposite corners opposite. -/
def Tile : Subgroup (Equiv.Perm (Fin 4)) where
  carrier := {g | ∀ i, g (i + 2) = g i + 2}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb i
    change a (b (i + 2)) = a (b i) + 2
    rw [hb, ha]
  inv_mem' := by
    intro a ha i
    rw [Equiv.Perm.inv_eq_iff_eq, ha]
    exact congrArg (· + 2) (a.apply_symm_apply i).symm

instance : DecidablePred (· ∈ Tile) := fun g =>
  inferInstanceAs (Decidable (∀ i, g (i + 2) = g i + 2))

/-- A quarter turn. -/
def quarter : Tile := ⟨finRotate 4, by decide⟩

/-- The half turn. -/
def half : Tile := ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide⟩

/-- Turning the tile over so that left and right change places. -/
def leftRight : Tile := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

/-- Turning the tile over so that near and far change places. -/
def nearFar : Tile := ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide⟩

/-- Turning the tile over about the diagonal through the corners `1` and `3`. -/
def diagonal : Tile := ⟨Equiv.swap 0 2, by decide⟩

/-- Turning the tile over about the other diagonal. -/
def otherDiagonal : Tile := ⟨Equiv.swap 1 3, by decide⟩

/-- A move `x` with `x² = e` forms a subgroup with `e`. -/
def pair (x : Tile) (hx : x * x = 1) : Subgroup Tile where
  carrier := {1, x}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl hx
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (inv_eq_of_mul_eq_one_left hx)

/-- The subgroup of `e`, the half turn, and the two ways to turn the tile over that exchange left with
right, or near with far. -/
def four : Subgroup Tile where
  carrier := {1, half, leftRight, nearFar}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide
  inv_mem' := by
    rintro a (rfl | rfl | rfl | rfl) <;>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> decide

theorem not_normal_pair {x y g : Tile} (hx : x * x = 1) (h : g * x * g⁻¹ = y) (h1 : y ≠ 1)
    (h2 : y ≠ x) : ¬ (pair x hx).Normal := by
  intro H
  have m := H.conj_mem x (Or.inr rfl) g
  rw [h] at m
  exact m.elim h1 h2

theorem leftRight_not_normal : ¬ (pair leftRight (by decide)).Normal :=
  not_normal_pair (g := quarter) (y := nearFar) _ (by decide) (by decide) (by decide)

theorem four_normal : four.Normal := by
  refine ⟨?_⟩
  rintro n (rfl | rfl | rfl | rfl) g <;>
    change _ = _ ∨ _ = _ ∨ _ = _ ∨ _ = _ <;> revert g <;> decide

/-- `grp.cosets.normal-subgroup/tile-sets`: the tile has eight moves, and four of them turn it over
(they reverse the order of the corners). `e` with the half turn is normal, and so is the subgroup
with four elements; `e` with the exchange of left and right is not, nor is `e` with a turn about
either diagonal. The half turn is its only conjugate. A quarter turn carries the exchange of left and
right to that of near and far and back, and each diagonal to the other. -/
theorem tile_sets :
    Nat.card Tile = 8 ∧
    Nat.card {g : Tile // ∀ i, g.1 (i + 1) = g.1 i - 1} = 4 ∧
    (pair half (by decide)).Normal ∧
    ¬ (pair leftRight (by decide)).Normal ∧
    four.Normal ∧
    ¬ (pair diagonal (by decide)).Normal ∧
    ¬ (pair otherDiagonal (by decide)).Normal ∧
    (∀ g : Tile, g * half * g⁻¹ = half) ∧
    quarter * leftRight * quarter⁻¹ = nearFar ∧
    quarter * nearFar * quarter⁻¹ = leftRight ∧
    quarter * diagonal * quarter⁻¹ = otherDiagonal ∧
    quarter * otherDiagonal * quarter⁻¹ = diagonal := by
  have hh : ∀ g : Tile, g * half * g⁻¹ = half := by decide
  refine ⟨?_, ?_, ⟨?_⟩, leftRight_not_normal, four_normal,
    not_normal_pair (g := quarter) (y := otherDiagonal) _ (by decide) (by decide) (by decide),
    not_normal_pair (g := quarter) (y := diagonal) _ (by decide) (by decide) (by decide),
    hh, by decide, by decide, by decide, by decide⟩
  · rw [Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_eq_fintype_card]; decide
  · rintro n (rfl | rfl) g
    · exact Or.inl (by simp)
    · exact Or.inr (hh g)

/-- `grp.cosets.normal-subgroup/without-rivals`: in every group, finite or not, each `gHg⁻¹` is a
subgroup with as many elements as `H`. So a subgroup with `5` elements that is the only one is equal
to each `gHg⁻¹`, and is normal. Such a group exists. -/
theorem without_rivals :
    (∀ (G : Type*) [Group G] (H : Subgroup G), Nat.card H = 5 →
      (∀ K : Subgroup G, Nat.card K = 5 → K = H) →
      H.Normal ∧ ∀ g : G, conj g H = H ∧
        ∃ K : Subgroup G, (K : Set G) = conj g H ∧ Nat.card K = 5) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G), Nat.card H = 5 ∧
      ∀ K : Subgroup G, Nat.card K = 5 → K = H) := by
  constructor
  · intro G _ H h5 only
    have key : ∀ g : G, ((H.map (MulAut.conj g).toMonoidHom : Subgroup G) : Set G) = conj g H :=
      fun g => rfl
    have c : ∀ g : G, Nat.card (H.map (MulAut.conj g).toMonoidHom : Subgroup G) = 5 :=
      fun g => (card_conj g H).trans h5
    have e : ∀ g : G, conj g H = H := fun g => by rw [← key g, only _ (c g)]
    exact ⟨⟨fun n hn g => (e g).subset ⟨n, hn, rfl⟩⟩, fun g => ⟨e g, _, key g, c g⟩⟩
  · have h : Nat.card (Multiplicative (ZMod 5)) = 5 := by simp
    refine ⟨Multiplicative (ZMod 5), inferInstance, ⊤, by rw [Subgroup.card_top, h], ?_⟩
    intro K hK
    exact Subgroup.eq_top_of_card_eq K (hK.trans h.symm)

/-- `grp.cosets.normal-subgroup/leaves-four-alone`: in `S₄` the subgroup of the permutations that
leave `4` where it is contains `(1 2)`, and `(1 4)(1 2)(1 4)⁻¹ = (2 4)` moves `4`. So it is not
normal. -/
theorem leaves_four_alone :
    (∀ g : Equiv.Perm (Fin 4), g ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ↔
      g 3 = 3) ∧
    Equiv.swap (0 : Fin 4) 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) ∧
    Equiv.swap (0 : Fin 4) 3 * Equiv.swap 0 1 * (Equiv.swap 0 3)⁻¹ = Equiv.swap 1 3 ∧
    Equiv.swap (1 : Fin 4) 3 3 ≠ 3 ∧
    ¬ (MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4)).Normal := by
  have m : Equiv.swap (0 : Fin 4) 1 ∈ MulAction.stabilizer (Equiv.Perm (Fin 4)) (3 : Fin 4) := by
    change Equiv.swap (0 : Fin 4) 1 3 = 3
    decide
  have c : Equiv.swap (0 : Fin 4) 3 * Equiv.swap 0 1 * (Equiv.swap 0 3)⁻¹ = Equiv.swap 1 3 := by
    decide
  refine ⟨fun g => Iff.rfl, m, c, by decide, fun H => ?_⟩
  have h := H.conj_mem _ m (Equiv.swap 0 3)
  rw [c] at h
  exact absurd (show Equiv.swap (1 : Fin 4) 3 3 = 3 from h) (by decide)

/-- The invertible real `2 × 2` matrices with determinant `1` or `-1`. -/
def detOneOrMinusOne : Subgroup (GL (Fin 2) ℝ) where
  carrier := {A | A.1.det = 1 ∨ A.1.det = -1}
  one_mem' := by simp
  mul_mem' := by rintro A B (hA | hA) (hB | hB) <;> simp [hA, hB]
  inv_mem' := by
    rintro A (hA | hA) <;> simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv, hA]

/-- `grp.cosets.normal-subgroup/plus-minus-one`: among the invertible real `2 × 2` matrices those
with determinant `1` or `-1` form a subgroup, it is normal, and `det (PAP⁻¹) = det A`. -/
theorem plus_minus_one :
    (∃ H : Subgroup (GL (Fin 2) ℝ),
      (H : Set (GL (Fin 2) ℝ)) = {A | A.1.det = 1 ∨ A.1.det = -1}) ∧
    (∀ H : Subgroup (GL (Fin 2) ℝ),
      (H : Set (GL (Fin 2) ℝ)) = {A | A.1.det = 1 ∨ A.1.det = -1} → H.Normal) ∧
    (∀ P A : GL (Fin 2) ℝ, (P * A * P⁻¹).1.det = P.1.det * A.1.det * (P.1.det)⁻¹ ∧
      (P * A * P⁻¹).1.det = A.1.det) := by
  have d : ∀ P A : GL (Fin 2) ℝ, (P * A * P⁻¹).1.det = P.1.det * A.1.det * (P.1.det)⁻¹ := by
    intro P A
    simp [Matrix.coe_units_inv, Matrix.det_nonsing_inv]
  have d' : ∀ P A : GL (Fin 2) ℝ, (P * A * P⁻¹).1.det = A.1.det := by
    intro P A
    have hP : P.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 P.isUnit).ne_zero
    rw [d]
    field_simp
  refine ⟨⟨detOneOrMinusOne, rfl⟩, fun H hH => ⟨fun A hA P => ?_⟩, fun P A => ⟨d P A, d' P A⟩⟩
  rw [← SetLike.mem_coe, hH] at hA ⊢
  change (P * A * P⁻¹).1.det = 1 ∨ (P * A * P⁻¹).1.det = -1
  rw [d']
  exact hA

/-- `grp.cosets.normal-subgroup/which-conjugate`: in every group `anb = ab x` holds exactly for
`x = b⁻¹nb`, and this `x` lies in `N`. None of `n`, `bnb⁻¹` and `a⁻¹na` can take its place in general:
all three fail together for the even permutations in `S₄`. -/
theorem which_conjugate :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (n a b : G), n ∈ N →
      (∀ x : G, a * n * b = a * b * x ↔ x = b⁻¹ * n * b) ∧ b⁻¹ * n * b ∈ N) ∧
    (∃ (G : Type) (_ : Group G) (N : Subgroup G) (n a b : G), N.Normal ∧ n ∈ N ∧
      a * n * b ≠ a * b * n ∧ a * n * b ≠ a * b * (b * n * b⁻¹) ∧
      a * n * b ≠ a * b * (a⁻¹ * n * a)) := by
  constructor
  · intro G _ N hN n a b hn
    refine ⟨fun x => ⟨fun h => ?_, fun h => by rw [h]; group⟩, ?_⟩
    · have : x = (a * b)⁻¹ * (a * n * b) := by rw [h]; group
      rw [this]; group
    · simpa using hN.conj_mem n hn b⁻¹
  · refine ⟨Equiv.Perm (Fin 4), inferInstance, alternatingGroup (Fin 4),
      Equiv.swap 0 1 * Equiv.swap 2 3, 1, Equiv.swap 0 1 * Equiv.swap 1 2, inferInstance, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup]; decide
    · decide

/-- `grp.cosets.normal-subgroup/equal-or-only-inside`: in every group `gn = n'g` with
`n' = gng⁻¹` in `N`. But `gn = ng` can fail: in `S₃`, for the normal subgroup
`{e, (1 2 3), (1 3 2)}`, conjugation by `(1 2)` makes `(1 2 3)` into `(1 3 2)`. -/
theorem equal_or_only_inside :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (n g : G), n ∈ N →
      g * n = (g * n * g⁻¹) * g ∧ g * n * g⁻¹ ∈ N) ∧
    (∃ N : Subgroup (Equiv.Perm (Fin 3)), N.Normal ∧
      (N : Set (Equiv.Perm (Fin 3))) = {1, c[0, 1, 2], c[0, 2, 1]} ∧
      Equiv.swap 0 1 * c[0, 1, 2] * (Equiv.swap 0 1)⁻¹ = (c[0, 2, 1] : Equiv.Perm (Fin 3)) ∧
      (c[0, 2, 1] : Equiv.Perm (Fin 3)) ≠ c[0, 1, 2] ∧
      Equiv.swap 0 1 * c[0, 1, 2] ≠ (c[0, 1, 2] * Equiv.swap 0 1 : Equiv.Perm (Fin 3))) := by
  refine ⟨fun G _ N hN n g hn => ⟨by group, hN.conj_mem n hn g⟩,
    alternatingGroup (Fin 3), inferInstance, ?_, by decide, by decide, by decide⟩
  ext g
  rw [SetLike.mem_coe, Equiv.Perm.mem_alternatingGroup]
  change _ ↔ g = 1 ∨ g = c[0, 1, 2] ∨ g = c[0, 2, 1]
  revert g
  decide

/-- `grp.cosets.normal-subgroup/two-elements`: if a normal subgroup has just the two elements `e` and
`z`, then `gzg⁻¹` lies in it and is not `e`, so it is `z`, and `gz = zg` for every `g`. -/
theorem two_elements (G : Type*) [Group G] (N : Subgroup G) [hN : N.Normal] (z : G) (hz : z ≠ 1)
    (h : (N : Set G) = {1, z}) (g : G) :
    g * z * g⁻¹ ∈ N ∧ g * z * g⁻¹ ≠ 1 ∧ g * z * g⁻¹ = z ∧ g * z = z * g := by
  have m : g * z * g⁻¹ ∈ N := hN.conj_mem z (h.superset (Or.inr rfl)) g
  have n1 : g * z * g⁻¹ ≠ 1 := fun e => hz (conj_eq_one_iff.1 e)
  have e : g * z * g⁻¹ = z := (h.subset m).resolve_left n1
  exact ⟨m, n1, e, mul_inv_eq_iff_eq_mul.1 e⟩

/-- `x` lies in `cN` exactly when `c⁻¹x` lies in `N`. -/
theorem mem_coset {G : Type*} [Group G] {N : Subgroup G} {c x : G} :
    x ∈ (fun n => c * n) '' (N : Set G) ↔ c⁻¹ * x ∈ N :=
  ⟨by rintro ⟨n, hn, rfl⟩; simpa using hn, fun h => ⟨_, h, by simp⟩⟩

/-- `grp.cosets.normal-subgroup/which-in-the-coset`: in every group `am bn`, `mn ab` and
`am an a⁻¹b` lie in `abN`. `bn am` lies in `baN`, and it lies in `abN` exactly when `b⁻¹a⁻¹ba` lies in
`N`. This can fail. -/
theorem which_in_the_coset :
    (∀ (G : Type*) [Group G] (N : Subgroup G) [N.Normal] (a b m n : G), m ∈ N → n ∈ N →
      a * m * (b * n) ∈ (fun k => a * b * k) '' (N : Set G) ∧
      m * n * (a * b) ∈ (fun k => a * b * k) '' (N : Set G) ∧
      a * m * (a * n) * (a⁻¹ * b) ∈ (fun k => a * b * k) '' (N : Set G) ∧
      b * n * (a * m) ∈ (fun k => b * a * k) '' (N : Set G) ∧
      (b * n * (a * m) ∈ (fun k => a * b * k) '' (N : Set G) ↔ b⁻¹ * a⁻¹ * b * a ∈ N)) ∧
    (∃ (G : Type) (_ : Group G) (N : Subgroup G) (a b m n : G), N.Normal ∧ m ∈ N ∧ n ∈ N ∧
      b * n * (a * m) ∉ (fun k => a * b * k) '' (N : Set G)) := by
  constructor
  · intro G _ N hN a b m n hm hn
    have c : ∀ k ∈ N, ∀ g : G, g⁻¹ * k * g ∈ N := fun k hk g => by
      simpa using hN.conj_mem k hk g⁻¹
    refine ⟨mem_coset.2 ?_, mem_coset.2 ?_, mem_coset.2 ?_, mem_coset.2 ?_, mem_coset.trans ?_⟩
    · convert N.mul_mem (c m hm b) hn using 1; group
    · convert c _ (N.mul_mem hm hn) (a * b) using 1; group
    · convert N.mul_mem (c m hm b) (c n hn (a⁻¹ * b)) using 1; group
    · convert N.mul_mem (c n hn a) hm using 1; group
    · have e : (a * b)⁻¹ * (b * n * (a * m)) = b⁻¹ * a⁻¹ * b * a * (a⁻¹ * n * a * m) := by group
      rw [e]
      exact N.mul_mem_cancel_right (N.mul_mem (c n hn a) hm)
  · refine ⟨Equiv.Perm (Fin 3), inferInstance, ⊥, Equiv.swap 0 1, Equiv.swap 1 2, 1, 1,
      inferInstance, one_mem _, one_mem _, fun h => ?_⟩
    have h' := Subgroup.mem_bot.1 (mem_coset.1 h)
    revert h'
    decide

/-- `grp.cosets.normal-subgroup/passes-up`: let `K` be normal in `N` and `N` normal in `G`. The second
and the third line hold in every group, and the last follows from the fourth. The fourth does not
follow: for the moves of the tile, `K` of `e` and the exchange of left and right is normal in a
normal subgroup `N` with four elements, but some `gkg⁻¹` lies outside `K`, and `K` is not normal. -/
theorem passes_up :
    (∀ (G : Type*) [Group G] (K N : Subgroup G), K ≤ N → (K.subgroupOf N).Normal → N.Normal →
      ∀ k ∈ K, (∀ g : G, g * k * g⁻¹ ∈ N) ∧ ∀ n ∈ N, n * k * n⁻¹ ∈ K) ∧
    (∀ (G : Type*) [Group G] (K : Subgroup G), (∀ k ∈ K, ∀ g : G, g * k * g⁻¹ ∈ K) → K.Normal) ∧
    (∃ K N : Subgroup Tile, (K : Set Tile) = {1, leftRight} ∧ Nat.card N = 4 ∧ K ≤ N ∧
      (K.subgroupOf N).Normal ∧ N.Normal ∧ (∃ k ∈ K, ∃ g : Tile, g * k * g⁻¹ ∉ K) ∧
      ¬ K.Normal) := by
  refine ⟨fun G _ K N hKN hK hN k hk => ⟨hN.conj_mem k (hKN hk), fun n hn => ?_⟩,
    fun G _ K h => ⟨h⟩, pair leftRight (by decide), four, rfl, ?_, ?_, ⟨?_⟩, four_normal, ?_,
    leftRight_not_normal⟩
  · exact hK.conj_mem ⟨k, hKN hk⟩ hk ⟨n, hn⟩
  · have : (four : Set Tile) = (({1, half, leftRight, nearFar} : Finset Tile) : Set Tile) := by
      simp only [Finset.coe_insert, Finset.coe_singleton]; rfl
    change Nat.card (four : Set Tile) = 4
    rw [this, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    decide
  · rintro x (rfl | rfl)
    · exact one_mem _
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rintro ⟨x, hx⟩ (h | h) ⟨g, hg⟩
    · exact Or.inl (by simp only [Subgroup.coe_subtype] at h; subst h; simp)
    · simp only [Subgroup.coe_subtype] at h
      subst h
      refine Or.inr ?_
      change g * leftRight * g⁻¹ = leftRight
      rcases hg with rfl | rfl | rfl | rfl <;> decide
  · refine ⟨leftRight, Or.inr rfl, quarter, ?_⟩
    rw [show quarter * leftRight * quarter⁻¹ = nearFar by decide]
    rintro (h | h) <;> revert h <;> decide

/-- `grp.cosets.normal-subgroup/in-between`: if `N` is normal in `G` and `N ≤ H`, then `N` is normal
in `H`. `H` need not be normal in `G`: `N = {e}` is normal and lies in every subgroup `H`, and some
group has a subgroup that is not normal. -/
theorem in_between :
    (∀ (G : Type*) [Group G] (N H : Subgroup G), N.Normal → N ≤ H → (N.subgroupOf H).Normal) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G), (⊥ : Subgroup G).Normal ∧ ⊥ ≤ H) ∧
    (∃ (G : Type) (_ : Group G) (N H : Subgroup G), N.Normal ∧ N ≤ H ∧ (N.subgroupOf H).Normal ∧
      ¬ H.Normal) :=
  ⟨fun _ _ _ _ hN _ => hN.subgroupOf _, fun _ _ _ => ⟨inferInstance, bot_le⟩,
    Tile, inferInstance, ⊥, pair leftRight (by decide), inferInstance, bot_le, inferInstance,
    leftRight_not_normal⟩

/-- The shifts `q ↦ q + m` of the rational numbers by whole numbers `m`. -/
def shifts : Subgroup (Equiv.Perm ℚ) where
  carrier := {f | ∃ m : ℤ, ∀ q, f q = q + m}
  one_mem' := ⟨0, fun q => by simp⟩
  mul_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨n + m, fun q => by rw [Equiv.Perm.mul_apply, hn, hm]; push_cast; ring⟩
  inv_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨-m, fun q => by rw [Equiv.Perm.inv_eq_iff_eq, hm]; push_cast; ring⟩

/-- `grp.cosets.normal-subgroup/finite-and-one`: in every group `gHg⁻¹` has as many elements as `H`.
If `H` is finite and `gHg⁻¹ ⊆ H` for one `g`, then `gHg⁻¹ = H`. For an infinite `H` this can fail:
take the shifts of `ℚ` by whole numbers, and let `g` double each number. -/
theorem finite_and_one :
    (∀ (G : Type*) [Group G] (H : Subgroup G) (g : G), Nonempty (H ≃ conj g H)) ∧
    (∀ (G : Type*) [Group G] (H : Subgroup G) [Finite H] (g : G), conj g H ⊆ H →
      conj g H = H) ∧
    (∃ (G : Type) (_ : Group G) (H : Subgroup G) (g : G), Infinite H ∧ conj g H ⊆ H ∧
      conj g H ≠ H) := by
  refine ⟨fun G _ H g => ⟨Equiv.Set.image _ (H : Set G) fun a b h => by simpa using h⟩,
    fun G _ H _ g h => ?_, ?_⟩
  · refine Set.eq_of_subset_of_ncard_le h (le_of_eq ?_) (Set.toFinite (H : Set G))
    exact (card_conj g H).symm
  · let g : Equiv.Perm ℚ := Equiv.mulLeft₀ 2 two_ne_zero
    have hg : ∀ q, g q = 2 * q := fun q => rfl
    have hs : ∀ m : ℤ, Equiv.addRight (m : ℚ) ∈ shifts := fun m => ⟨m, fun q => rfl⟩
    have key : ∀ h : Equiv.Perm ℚ, ∀ m : ℤ, (∀ q, h q = q + m) →
        ∀ q, (g * h * g⁻¹) q = q + 2 * m := by
      intro h m hm q
      obtain ⟨p, rfl⟩ := g.surjective q
      change g (h (g.symm (g p))) = _
      rw [g.symm_apply_apply, hm, hg, hg]; ring
    refine ⟨Equiv.Perm ℚ, inferInstance, shifts, g, ?_, ?_, fun e => ?_⟩
    · refine Infinite.of_injective (fun m : ℤ => (⟨_, hs m⟩ : shifts)) fun m n h => ?_
      have := congrArg (fun f : shifts => f.1 0) h
      simpa using this
    · rintro _ ⟨h, ⟨m, hm⟩, rfl⟩
      exact ⟨2 * m, fun q => by push_cast; exact key h m hm q⟩
    · obtain ⟨h, ⟨m, hm⟩, hh⟩ := e.superset (hs 1)
      have h1 := key h m hm 0
      rw [show g * h * g⁻¹ = Equiv.addRight ((1 : ℤ) : ℚ) from hh] at h1
      have h2 : (1 : ℤ) = 2 * m := by
        have : ((1 : ℤ) : ℚ) = 2 * m := by simpa using h1
        exact_mod_cast this
      omega

end Arche.Drills.Items.NormalSubgroup
