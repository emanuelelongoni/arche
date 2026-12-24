import Mathlib

noncomputable section
namespace Arche.Lessons.Products.Hyperoctahedral
open Matrix Equiv Function SemidirectProduct
variable {n : ℕ}

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The real matrix space. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Row and column uniqueness, with signs on the support. -/
def Signed (g : Mat n) : Prop :=
  (∀ i, ∃! j, g i j ≠ 0) ∧ (∀ j, ∃! i, g i j ≠ 0) ∧
  ∀ i j, g i j ≠ 0 → g i j = 1 ∨ g i j = -1

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The action on functions by inverse substitution. -/
def shift (n : ℕ) : Perm (Fin n) →* MulAut (Fin n → ℤˣ) where
  toFun p := {
    toFun := fun f i => f (p.symm i)
    invFun := fun f i => f (p i)
    left_inv := by intro f; funext i; simp
    right_inv := by intro f; funext i; simp
    map_mul' := by intros; rfl }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Pairs with (f,p)(h,q) = (i ↦ f i * h (p⁻¹ i), p*q). -/
abbrev Wreath (n : ℕ) := SemidirectProduct _ _ (shift n)

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Real sign. -/
def signR (u : ℤˣ) : ℝ := (u.val : ℝ)

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The two units give exactly the real signs. -/
theorem signs (u : ℤˣ) : signR u = 1 ∨ signR u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [signR]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Realisation of signs is faithful. -/
theorem signInj : Injective signR := by
  intro u v h
  exact Units.ext (Int.cast_injective (α := ℝ) h)

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Diagonal part. -/
def diagS (f : Fin n → ℤˣ) : Mat n := diagonal (fun i => signR (f i))

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Mathlib permMatrix has the transposed convention, so use the inverse. -/
def P (p : Perm (Fin n)) : Mat n := p⁻¹.permMatrix ℝ

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The proposed map Ψ. -/
def rep (a : Wreath n) := diagS a.left * P a.right

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Coordinate action, including on standard basis vectors. -/
theorem act (a : Wreath n) (x : Fin n → ℝ) (i : Fin n) :
    (rep a *ᵥ x) i = signR (a.left i) * x (a.right.symm i) := by
  rw [rep, ← mulVec_mulVec, diagS, mulVec_diagonal, P, permMatrix_mulVec]
  rfl

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
factorisation: the column indexed by j. -/
theorem entry (a : Wreath n) (i j : Fin n) :
    rep a i j = if i = a.right j then signR (a.left i) else 0 := by
  have h := act a (Pi.single j 1) i
  rw [mulVec_single_one, Pi.single_apply] at h
  simpa [Matrix.col, mul_ite, Equiv.symm_apply_eq] using h

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
factorisation: support reads off the permutation. -/
theorem supportRep (a : Wreath n) (i j : Fin n) :
    rep a i j ≠ 0 ↔ i = a.right j := by
  rw [entry]
  rcases signs (a.left i) with h | h <;> simp [h]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
factorisation: every pair gives a signed matrix. -/
theorem signedRep (a : Wreath n) : Signed (rep a) := by
  simp only [Signed, supportRep]
  refine ⟨fun i => ⟨a.right.symm i, by simp, fun j h => ?_⟩,
    fun j => ⟨a.right j, rfl, fun _ h => h⟩, fun i j h => ?_⟩
  · exact (a.right.symm_apply_eq.mpr h).symm
  · rw [entry, ite_eq_left h]
    exact signs _

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
factorisation: the nonzero entries recover the signs as well. -/
theorem repInj : Injective (rep (n := n)) := by
  intro a b h
  have hp : a.right = b.right := by
    apply Equiv.ext
    intro j
    apply (supportRep b _ j).mp
    rw [← h]
    exact (supportRep a _ _).mpr rfl
  refine SemidirectProduct.ext ?_ hp
  funext i
  apply signInj
  have he := congrArg (fun g : Mat n => g i (b.right.symm i)) h
  simpa [entry, hp] using he

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
factorisation: choose the row in each column, then place its sign there. -/
theorem factorisation (g : Mat n) : Signed g ↔ ∃! a : Wreath n, rep a = g := by
  constructor
  · intro hg
    choose p hp using fun j => (hg.2.1 j).exists
    have inj : Injective p := by
      intro i j h
      exact (hg.1 (p i)).unique (hp i) (h.symm ▸ hp j : g (p i) j ≠ 0)
    let σ := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
    have col : ∀ j, g (σ j) j ≠ 0 := hp
    have ex : ∀ i, ∃ u : ℤˣ, signR u = g i (σ.symm i) := by
      intro i
      have hi := col (σ.symm i)
      rw [σ.apply_symm_apply] at hi
      rcases hg.2.2 _ _ hi with e | e
      · exact ⟨1, by simp [e, signR]⟩
      · exact ⟨-1, by simp [e, signR]⟩
    choose f hf using ex
    suffices he : rep (⟨f, σ⟩ : Wreath n) = g from
      ⟨_, he, fun _ h => repInj (h.trans he.symm)⟩
    ext i j
    rw [entry]
    change (if i = σ j then signR (f i) else 0) = _
    split
    · next e => rw [hf, e, σ.symm_apply_apply]
    · next e => exact Eq.symm (Classical.byContradiction fun h => e ((hg.2.1 j).unique h (col j)))
  · rintro ⟨a, rfl, _⟩
    exact signedRep a

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
multiplication-rule: move the diagonal through P by inverse substitution. -/
theorem slide (p : Perm (Fin n)) (f : Fin n → ℤˣ) :
    P p * diagS f = diagS (shift n p f) * P p := by
  apply Matrix.mulVec_injective
  funext x i
  simp only [← mulVec_mulVec, P, diagS, permMatrix_mulVec, Function.comp_apply,
    mulVec_diagonal]
  rfl

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
multiplication-rule: combine the two diagonals and the two permutations. -/
theorem multiplicationRule (a b : Wreath n) : rep (a*b) = rep a * rep b := by
  have pp : P a.right * P b.right = P (a.right*b.right) := by
    simp only [P, _root_.mul_inv_rev, permMatrix_mul]
  have dd : diagS (a*b).left = diagS a.left * diagS (shift n a.right b.left) := by
    simp [diagS, diagonal_mul_diagonal, signR]
  rw [rep, rep, rep, mul_assoc (diagS a.left), ← mul_assoc (P _), slide,
    mul_assoc (diagS (shift _ _ _)), pp, ← mul_assoc, ← dd, mul_right]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Signed matrices with group structure transported from pairs. -/
def B (n : ℕ) := {g : Mat n // Signed g}

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: the underlying bijection. -/
def pairs (n : ℕ) : Wreath n ≃ B n :=
  Equiv.ofBijective (fun a => (⟨rep a, signedRep a⟩ : B n))
    ⟨fun _ _ h => repInj (congrArg Subtype.val h), by
      rintro ⟨g, hg⟩
      obtain ⟨a, rfl, _⟩ := (factorisation g).mp hg
      exact ⟨a, rfl⟩⟩

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: the group laws on the subtype. -/
instance : Group (B n) := (pairs n).symm.group

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: Ψ as a group isomorphism. -/
def psi (n : ℕ) : Wreath n ≃* B n := (pairs n).symm.mulEquiv.symm

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Underlying real matrix. -/
def mat (g : B n) : Mat n := g.val

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The transported operation is ordinary matrix multiplication. -/
theorem matMul (g h : B n) : mat (g*h) = mat g * mat h := by
  obtain ⟨a, rfl⟩ := (psi n).surjective g
  obtain ⟨b, rfl⟩ := (psi n).surjective h
  rw [← map_mul]
  exact multiplicationRule a b

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The identity is the identity matrix. -/
theorem matOne : mat (1 : B n) = 1 := by
  rw [← map_one (psi n)]
  change rep (1 : Wreath n) = 1
  simp [rep, diagS, P, signR, permMatrix_one]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: order by counting pairs. -/
theorem orderB (n : ℕ) : Nat.card (B n) = 2^n * n.factorial := by
  rw [Nat.card_congr ((psi n).symm.toEquiv.trans equivProd), Nat.card_eq_fintype_card]
  simp [Fintype.card_perm, Fintype.card_units_int]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: column inner products, with signs squaring to one. -/
theorem orthogonal (g : Mat n) (hg : Signed g) : gᵀ * g = 1 := by
  obtain ⟨a, rfl, _⟩ := (factorisation g).mp hg
  have hd : (diagS a.left)ᵀ * diagS a.left = 1 := by
    rw [diagS, diagonal_transpose, diagonal_mul_diagonal]
    convert diagonal_one (n := Fin n) (α := ℝ) using 2
    funext i
    rcases signs (a.left i) with h | h <;> simp [h]
  rw [rep, transpose_mul, mul_assoc, ← mul_assoc (diagS _)ᵀ, hd, one_mul,
    P, transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]


/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: inclusion in the orthogonal group. -/
def inclusion (n : ℕ) : B n →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun b := ⟨mat b, (mem_orthogonalGroup_iff' _ _).mpr (orthogonal _ b.property)⟩
  map_one' := Subtype.ext matOne
  map_mul' a b := Subtype.ext (matMul a b)

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: identify the matrix subtype with its subgroup image. -/
theorem included (n : ℕ) : Injective (inclusion n) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : Matrix.orthogonalGroup (Fin n) ℝ => u.val) h)

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: base and permutation subgroup embeddings. -/
def base (n : ℕ) : (Fin n → ℤˣ) →* B n := (psi n).toMonoidHom.comp inl

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: the coordinate subgroup. -/
def coord (n : ℕ) : Perm (Fin n) →* B n := (psi n).toMonoidHom.comp inr

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
wreath-isomorphism: normality by conjugation, then intersection and product. -/
theorem wreathIsomorphism (n : ℕ) :
    Injective (base n) ∧ Injective (coord n) ∧ (base n).range.Normal ∧
    (base n).range.IsComplement' (coord n).range := by
  refine ⟨(psi n).injective.comp inl_injective, (psi n).injective.comp inr_injective,
    ⟨?_⟩, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · rintro _ ⟨f, rfl⟩ g
    obtain ⟨a, rfl⟩ := (psi n).surjective g
    refine ⟨(a * inl f * a⁻¹).left, ?_⟩
    change psi n (inl _) = _ * psi n (inl f) * _
    rw [← map_mul, ← map_inv, ← map_mul]
    apply congrArg (psi n)
    apply SemidirectProduct.ext
    · rfl
    · simp
  · rw [Subgroup.disjoint_def]
    rintro _ ⟨f, rfl⟩ ⟨p, hp⟩
    have e : (inr p : Wreath n) = inl f := (psi n).injective hp
    have ef : (1 : Fin n → ℤˣ) = f := congrArg SemidirectProduct.left e
    rw [← ef, map_one]
  · apply Set.eq_univ_of_forall
    intro g
    obtain ⟨a, rfl⟩ := (psi n).surjective g
    refine ⟨_, ⟨a.left, rfl⟩, _, ⟨a.right, rfl⟩, ?_⟩
    change psi n (inl a.left) * psi n (inr a.right) = _
    rw [← map_mul, inl_left_mul_inr_right]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Points in the closed cube. -/
def Q (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, |x i| ≤ 1}

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Its sign vectors. -/
def V (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, x i = 1 ∨ x i = -1}

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Counting vertices by their sign vectors. -/
theorem vertexCount (n : ℕ) : Nat.card (V n) = 2^n := by
  let f : (Fin n → ℤˣ) → V n := fun x => ⟨signR ∘ x, fun i => signs (x i)⟩
  have bij : Bijective f := by
    refine ⟨fun x y h => funext fun i => signInj (congrFun (congrArg Subtype.val h) i), ?_⟩
    rintro ⟨x, hx⟩
    have ex (i) : ∃ u : ℤˣ, signR u = x i := by
      rcases hx i with e | e
      · exact ⟨1, by simp [e, signR]⟩
      · exact ⟨-1, by simp [e, signR]⟩
    choose y hy using ex
    exact ⟨y, Subtype.ext (funext hy)⟩
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_eq_fintype_card]
  simp [Fintype.card_units_int]

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
signed-permutations-preserve-the-cube: apply the same inclusion to the inverse. -/
theorem signedPermutationsPreserveTheCube (g : Mat n) (hg : Signed g) :
    g.mulVec '' Q n = Q n ∧ g.mulVec '' V n = V n := by
  have maps (b : B n) : Set.MapsTo (mat b).mulVec (Q n) (Q n) ∧
      Set.MapsTo (mat b).mulVec (V n) (V n) := by
    obtain ⟨a, rfl⟩ := (psi n).surjective b
    change Set.MapsTo (rep a).mulVec _ _ ∧ Set.MapsTo (rep a).mulVec _ _
    constructor
    · intro x hx i
      rw [act, abs_mul]
      rcases signs (a.left i) with h | h <;> simpa [h] using hx (a.right.symm i)
    · intro x hx i
      rw [act]
      rcases signs (a.left i) with h | h <;>
        rcases hx (a.right.symm i) with e | e <;> simp [h, e]
  have onto (S : Set (Fin n → ℝ)) (h : ∀ b : B n, Set.MapsTo (mat b).mulVec S S) :
      g.mulVec '' S = S := by
    let b : B n := ⟨g, hg⟩
    refine Set.Subset.antisymm (h b).image_subset (fun x hx => ⟨_, h b⁻¹ hx, ?_⟩)
    change mat b *ᵥ (mat b⁻¹ *ᵥ x) = x
    rw [mulVec_mulVec, ← matMul, mul_inv_cancel, matOne, one_mulVec]
  exact ⟨onto _ (fun b => (maps b).1), onto _ (fun b => (maps b).2)⟩


/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
vertices-force-a-signed-permutation: the core. -/
theorem verticesForceASignedPermutation (g : Mat n) (h : g.mulVec '' V n = V n) :
    Signed g := by
  have maps : Set.MapsTo g.mulVec (V n) (V n) := (Set.image_eq_iff_surjOn_mapsTo.mp h).2
  let u : Fin n → ℝ := fun _ => 1
  let flip (j : Fin n) : Fin n → ℝ := fun k => if k = j then -1 else 1
  have hu : u ∈ V n := fun _ => Or.inl rfl
  have hf (j) : flip j ∈ V n := by
    intro k
    unfold flip
    split <;> simp
  have diff (j i) : (g *ᵥ u) i - (g *ᵥ flip j) i = 2 * g i j := by
    have e : u - flip j = (2 : ℝ) • Pi.single j (1 : ℝ) := by
      funext k
      by_cases hk : k = j <;> norm_num [u, flip, Pi.single_apply, hk]
    rw [← Pi.sub_apply, ← mulVec_sub, e, mulVec_smul, mulVec_single_one]
    rfl
  have ternary (i j) : g i j = 0 ∨ g i j = 1 ∨ g i j = -1 := by
    have d := diff j i
    rcases maps hu i with a | a <;> rcases maps (hf j) i with b | b <;>
      rw [a, b] at d <;> solve | left; linarith | right; left; linarith | right; right; linarith
  have rows (i) : ∃! j, g i j ≠ 0 := by
    let v : Fin n → ℝ := fun j => if 0 ≤ g i j then 1 else -1
    have hv : v ∈ V n := by intro j; unfold v; split <;> simp
    have count : (g *ᵥ v) i = ((Finset.univ.filter fun j => g i j ≠ 0).card : ℝ) := by
      change ∑ j, g i j * v j = _
      have aligned (j) : g i j * v j = |g i j| := by
        unfold v
        split
        · next h => rw [mul_one, abs_of_nonneg h]
        · next h => rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]
      simp_rw [aligned]
      rw [← Finset.sum_boole]
      apply Finset.sum_congr rfl
      intro j _
      rcases ternary i j with e | e | e <;> norm_num [e]
    have one : (Finset.univ.filter fun j => g i j ≠ 0).card = 1 := by
      rcases maps hv i with e | e
      · exact_mod_cast count.symm.trans e
      · rw [e] at count
        have := (Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun j => g i j ≠ 0).card)
        linarith
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp one
    have iff (k) : g i k ≠ 0 ↔ k = j := by
      simpa using (show k ∈ Finset.univ.filter (fun l => g i l ≠ 0) ↔ k = j by rw [hj]; simp)
    exact ⟨j, (iff j).mpr rfl, fun k hk => (iff k).mp hk⟩
  have fin : (V n).Finite := by
    have e : V n = Set.univ.pi (fun _ : Fin n => ({1, -1} : Set ℝ)) := by
      ext x
      simp [V, Set.mem_pi]
    rw [e]
    exact Set.Finite.pi fun _ => by simp
  have inj : Set.InjOn g.mulVec (V n) := by
    rw [← fin.coe_toFinset] at h ⊢
    obtain ⟨hs, hm⟩ := Set.image_eq_iff_surjOn_mapsTo.mp h
    exact Finset.injOn_of_surjOn_of_card_le _ hm hs le_rfl
  have cols (j) : ∃ i, g i j ≠ 0 := by
    by_contra! hz
    have e : g *ᵥ u = g *ᵥ flip j := by
      funext i
      exact sub_eq_zero.mp ((diff j i).trans (by rw [hz, mul_zero]))
    have bad := congrFun (inj hu (hf j) e) j
    norm_num [u, flip] at bad
  -- Count n entries by indexing them by rows. Their columns cover Fin n.
  choose c hc using fun i => (rows i).exists
  have sur : Surjective c := by
    intro j
    obtain ⟨i, hi⟩ := cols j
    exact ⟨i, (rows i).unique (hc i) hi⟩
  have ci := Finite.injective_iff_surjective.mpr sur
  refine ⟨rows, fun j => ?_, fun i j hne => (ternary i j).resolve_left hne⟩
  obtain ⟨i, hi⟩ := cols j
  exact ⟨i, hi, fun k hk => ci (((rows k).unique (hc k) hk).trans
    ((rows i).unique (hc i) hi).symm)⟩

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
cube-forces-vertices: a corner admits no nontrivial midpoint. -/
def Corner (x : Fin n → ℝ) : Prop :=
  x ∈ Q n ∧ ∀ y ∈ Q n, ∀ z ∈ Q n, x = (1/2 : ℝ) • (y+z) → y = z

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
cube-forces-vertices: perturb a slack coordinate in both directions. -/
theorem corners (x : Fin n → ℝ) : Corner x ↔ x ∈ V n := by
  constructor
  · rintro ⟨hx, hc⟩ i
    by_contra! hi
    let δ := 1 - |x i|
    have pos : 0 < δ := by
      have := hx i
      unfold δ
      rcases le_total 0 (x i) with h | h
      · rw [abs_of_nonneg h] at *
        exact sub_pos.mpr (lt_of_le_of_ne this hi.1)
      · rw [abs_of_nonpos h] at *
        exact sub_pos.mpr (lt_of_le_of_ne this (by intro e; exact hi.2 (by linarith)))
    let d := δ • Pi.single i (1 : ℝ)
    have bound (j) : |d j| ≤ 1 - |x j| := by
      by_cases h : j = i
      · subst j
        simp [d, abs_of_pos pos, δ]
      · simpa [d, Pi.single_apply, h] using sub_nonneg.mpr (hx j)
    have plus : x+d ∈ Q n := fun j =>
      (abs_add_le (x j) (d j)).trans (by linarith [bound j])
    have minus : x-d ∈ Q n := fun j =>
      (abs_sub (x j) (d j)).trans (by linarith [bound j])
    have e := hc _ plus _ minus (by funext j; simp; ring)
    have bad := congrFun e i
    simp [d] at bad
    linarith
  · intro hx
    refine ⟨fun i => ?_, fun y hy z hz h => ?_⟩
    · rcases hx i with e | e <;> simp [e]
    · funext i
      have e := congrFun h i
      simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at e
      obtain ⟨a,b⟩ := abs_le.mp (hy i)
      obtain ⟨c,d⟩ := abs_le.mp (hz i)
      rcases hx i with t | t <;> linarith

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
cube-forces-vertices: the image contains a basis. Apply the inverse to midpoints. -/
theorem cubeForcesVertices (g : Mat n) (h : g.mulVec '' Q n = Q n) :
    IsUnit g ∧ g.mulVec '' V n = V n := by
  have sur : Surjective g.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℝ (Fin n)).span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [Pi.basisFun_apply]
    have hi : Pi.single i (1 : ℝ) ∈ Q n := by
      intro j
      by_cases e : j = i <;> simp [e]
    obtain ⟨v, _, hv⟩ := (Set.image_eq_iff_surjOn_mapsTo.mp h).1 hi
    exact ⟨v, hv⟩
  refine ⟨mulVec_surjective_iff_isUnit.mp sur, ?_⟩
  let e := LinearEquiv.ofBijective g.mulVecLin
    ⟨LinearMap.injective_iff_surjective.mpr sur, sur⟩
  have fwd : Set.MapsTo e (Q n) (Q n) := (Set.image_eq_iff_surjOn_mapsTo.mp h).2
  have bwd : Set.MapsTo e.symm (Q n) (Q n) := by
    intro x hx
    obtain ⟨y, hy, he⟩ := (Set.image_eq_iff_surjOn_mapsTo.mp h).1 hx
    change e y = x at he
    rwa [← he, e.symm_apply_apply]
  have preserves (u : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
      (a : Set.MapsTo u (Q n) (Q n)) (b : Set.MapsTo u.symm (Q n) (Q n)) :
      Set.MapsTo u (V n) (V n) := by
    intro x hx
    obtain ⟨hQ, hc⟩ := (corners x).mpr hx
    refine (corners _).mp ⟨a hQ, fun y hy z hz he => u.symm.injective
      (hc _ (b hy) _ (b hz) ?_)⟩
    simpa using congrArg u.symm he
  exact Set.Subset.antisymm (preserves e fwd bwd).image_subset
    (fun x hx => ⟨_, preserves e.symm bwd fwd hx, e.apply_symm_apply x⟩)


/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
The three assertions of grp.products.hyperoctahedral, in matrix coordinates. -/
def Claims (n : ℕ) : Prop :=
  (∀ g : Mat n, Signed g ↔ ∃! a : Wreath n, rep a = g) ∧
  (∀ a b : Wreath n, rep (a*b) = rep a * rep b) ∧
  (∃ e : Wreath n ≃* B n, ∀ a, mat (e a) = rep a) ∧
  (∀ g h : B n, mat (g*h) = mat g * mat h) ∧ mat (1 : B n) = 1 ∧
  Nat.card (B n) = 2^n * n.factorial ∧
  (∀ g : Mat n, Signed g → gᵀ * g = 1) ∧
  Injective (inclusion n) ∧ Nat.card (V n) = 2^n ∧
  (Injective (base n) ∧ Injective (coord n) ∧ (base n).range.Normal ∧
    (base n).range.IsComplement' (coord n).range) ∧
  ∀ g : Mat n, (Signed g ↔ g.mulVec '' Q n = Q n) ∧
    (Signed g ↔ g.mulVec '' V n = V n) ∧
    (Signed g ↔ gᵀ * g = 1 ∧ g.mulVec '' Q n = Q n)

/-- Source: grp.products.hyperoctahedral.proof-factor-out-the-signs-and-test-on-vertices.
Assemble the six named steps in order. -/
theorem factorOutTheSignsAndTestOnVertices (n : ℕ) : Claims n := by
  refine ⟨factorisation, multiplicationRule, ⟨psi n, fun _ => rfl⟩, matMul, matOne,
    orderB n, orthogonal, included n, vertexCount n, wreathIsomorphism n, fun g => ?_⟩
  have forward := signedPermutationsPreserveTheCube g
  have fromV := verticesForceASignedPermutation g
  have fromQ := cubeForcesVertices g
  exact ⟨⟨fun h => (forward h).1, fun h => fromV (fromQ h).2⟩,
    ⟨fun h => (forward h).2, fromV⟩,
    ⟨fun h => ⟨orthogonal g h, (forward h).1⟩, fun h => fromV (fromQ h.2).2⟩⟩

/-- Source: grp.products.hyperoctahedral. All three numbered parts for positive degree. -/
theorem hyperoctahedral (n : ℕ) [NeZero n] : Claims n :=
  factorOutTheSignsAndTestOnVertices n

end Arche.Lessons.Products.Hyperoctahedral
