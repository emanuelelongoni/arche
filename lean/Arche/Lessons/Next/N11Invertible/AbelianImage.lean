import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# In an abelian group only the determinant is left of a matrix
-/

namespace Arche.Lessons.Next.N11Invertible.AbelianImage

open Matrix
open scoped commutatorElement

variable {F : Type*} [Field F] {n : ℕ}

/-- The slide `E_ij(c)` as an invertible matrix. -/
def slide {i j : Fin n} (h : i ≠ j) (c : F) : GL (Fin n) F where
  val := transvection i j c
  inv := transvection i j (-c)
  val_inv := by rw [transvection_mul_transvection_same _ _ h]; simp
  inv_val := by rw [transvection_mul_transvection_same _ _ h]; simp

/-- The diagonal matrix with `d` at the place `i` and ones elsewhere; it is multiplicative
in `d`. -/
def diag (i : Fin n) : Fˣ →* GL (Fin n) F where
  toFun d :=
    { val := diagonal (Function.update 1 i (d : F))
      inv := diagonal (Function.update 1 i ((d⁻¹ : Fˣ) : F))
      val_inv := by
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k
        by_cases h : k = i <;> simp [h]
      inv_val := by
        rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k
        by_cases h : k = i <;> simp [h] }
  map_one' := Units.ext (by
    change diagonal _ = 1
    rw [← diagonal_one]; congr 1; funext k
    by_cases h : k = i <;> simp [h])
  map_mul' a b := Units.ext (by
    change diagonal _ = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]; congr 1; funext k
    by_cases h : k = i <;> simp [h])

lemma det_diag (i : Fin n) (d : Fˣ) : GeneralLinearGroup.det (diag i d) = d :=
  Units.ext (by
    change det (diagonal _) = _
    rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]; simp)

/-! ### Step 1: slides are commutators -/

/-- `D E_ij(a) D⁻¹ E_ij(a)⁻¹ = E_ij((d - 1) a)`. -/
lemma commutator_diag {i j : Fin n} (h : i ≠ j) (d : Fˣ) (a : F) :
    ⁅diag i d, slide h a⁆ = slide h (((d : F) - 1) * a) := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  change diagonal _ * transvection i j a
    = transvection i j _ * transvection i j a * diagonal _
  rw [transvection_mul_transvection_same _ _ h]
  ext r s
  rw [diagonal_mul, mul_diagonal]
  simp only [transvection, Function.update_apply, Pi.one_apply]
  by_cases hr : r = i
  · subst hr
    by_cases hs : s = j
    · subst hs; simp [h, h.symm]; ring
    · by_cases hrs : r = s
      · subst hrs; simp [Ne.symm hs]
      · simp [hrs, Ne.symm hs]
  · by_cases hrs : r = s
    · subst hrs; simp [hr, Ne.symm hr]
    · simp [hrs, Ne.symm hr]

/-- The commutator of `E_ik(c)` and `E_kj(1)` is `E_ij(c)`. -/
lemma commutator_slides {i j k : Fin n} (h : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : F) :
    ⁅slide hik c, slide hkj 1⁆ = slide h c := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  change transvection i k c * transvection k j 1
    = transvection i j c * transvection k j 1 * transvection i k c
  simp only [transvection, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    single_mul_single_same, single_mul_single_of_ne _ _ _ _ h.symm,
    single_mul_single_of_ne _ _ _ _ hkj.symm, mul_one, Matrix.zero_mul]
  abel

/-- A field with no element other than `0` and `1` does not have more than two elements. -/
lemma small (h : ¬ ∃ d : F, d ≠ 0 ∧ d ≠ 1) : ¬ 2 < ENat.card F := by
  classical
  push Not at h
  have inj : Function.Injective fun x : F => decide (x = 0) := by
    intro x y hxy
    have hxy : x = 0 ↔ y = 0 := by simpa using hxy
    by_cases hx : x = 0
    · rw [hx, hxy.1 hx]
    · rw [h x hx, h y fun hy => hx (hxy.2 hy)]
  have := ENat.card_le_card_of_injective inj
  simpa using this

variable {A : Type*} [CommGroup A]

/-- A homomorphism to an abelian group sends every commutator to `1`. -/
lemma forgets {G : Type*} [Group G] (φ : G →* A) (a b : G) : φ ⁅a, b⁆ = 1 := by
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, mul_comm]

/-- Step 1: a homomorphism to an abelian group sends every slide to `1`. -/
lemma slide_trivial (hF : n ≠ 2 ∨ 2 < ENat.card F) (φ : GL (Fin n) F →* A)
    {i j : Fin n} (h : i ≠ j) (c : F) : φ (slide h c) = 1 := by
  by_cases hd : ∃ d : F, d ≠ 0 ∧ d ≠ 1
  · obtain ⟨d, h0, h1⟩ := hd
    have := commutator_diag h (Units.mk0 d h0) (c / (d - 1))
    rw [Units.val_mk0, mul_div_cancel₀ _ (sub_ne_zero.2 h1)] at this
    rw [← this, forgets]
  · have hn : n ≠ 2 := hF.resolve_right (small hd)
    obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
      have hij := Fin.val_ne_of_ne h
      by_contra hk
      push Not at hk
      have key : ∀ m, m < n → m ≠ i.1 → m = j.1 := fun m hm hi =>
        congrArg Fin.val (hk ⟨m, hm⟩ fun e => hi (congrArg Fin.val e))
      have a0 := key 0; have a1 := key 1; have a2 := key 2
      have := i.2; have := j.2
      omega
    rw [← commutator_slides h hk.1.symm hk.2 c, forgets]

/-! ### Step 2: what is left is the determinant -/

/-- The products of slides. The inverse of a slide is a slide, so they are a group. -/
def slides (F : Type*) [Field F] (n : ℕ) : Subgroup (GL (Fin n) F) :=
  Subgroup.closure {g | ∃ (i j : Fin n) (h : i ≠ j) (c : F), g = slide h c}

/-- The cited reduction: products of slides turn `g` into `diag(1, …, 1, det g)`. It is taken from
the theorem that slides generate the matrices of determinant one. -/
lemma reduction (i : Fin n) (g : GL (Fin n) F) :
    ∃ P ∈ slides F n, ∃ Q ∈ slides F n, P * g * Q = diag i (GeneralLinearGroup.det g) := by
  have gen : ∀ s : SpecialLinearGroup (Fin n) F, SpecialLinearGroup.toGL s ∈ slides F n := by
    intro s
    have hs : s ∈ Subgroup.closure (Set.range (TransvectionStruct.toSpecialLinearGroup :
        TransvectionStruct (Fin n) F → SpecialLinearGroup (Fin n) F)) := by
      rw [SpecialLinearGroup.closure_range_toSpecialLinearGroup_eq_top_of_field]
      exact Subgroup.mem_top s
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨t, rfl⟩ := hs
      exact Subgroup.subset_closure ⟨t.i, t.j, t.hij, t.c, Units.ext rfl⟩
    | one => rw [map_one]; exact one_mem _
    | mul a b _ _ ha hb => rw [map_mul]; exact mul_mem ha hb
    | inv a _ ha => rw [map_inv]; exact inv_mem ha
  have hdet : GeneralLinearGroup.det (diag i (GeneralLinearGroup.det g) * g⁻¹) = 1 := by
    rw [map_mul, det_diag, map_inv, mul_inv_cancel]
  refine ⟨diag i (GeneralLinearGroup.det g) * g⁻¹, ?_, 1, one_mem _, by group⟩
  have := gen ⟨(diag i (GeneralLinearGroup.det g) * g⁻¹ : GL (Fin n) F).1,
    congrArg Units.val hdet⟩
  convert this using 1
  exact Units.ext rfl

/-- Steps 1 to 3, part (a). -/
theorem through_det (hn : 1 ≤ n) (hF : n ≠ 2 ∨ 2 < ENat.card F) (φ : GL (Fin n) F →* A) :
    ∃! ψ : Fˣ →* A, ∀ g, φ g = ψ (GeneralLinearGroup.det g) := by
  let l : Fin n := ⟨n - 1, by omega⟩
  have triv : ∀ P ∈ slides F n, φ P = 1 := by
    intro P hP
    have : slides F n ≤ φ.ker := by
      refine (Subgroup.closure_le _).2 ?_
      rintro _ ⟨i, j, h, c, rfl⟩
      exact slide_trivial hF φ h c
    exact this hP
  refine ⟨φ.comp (diag l), fun g => ?_, fun ψ hψ => ?_⟩
  · obtain ⟨P, hP, Q, hQ, h⟩ := reduction l g
    rw [MonoidHom.comp_apply, ← h, map_mul, map_mul, triv P hP, triv Q hQ, one_mul, mul_one]
  · -- Step 3: every `d` is the determinant of `diag(1, …, 1, d)`.
    ext d
    rw [MonoidHom.comp_apply, hψ, det_diag]

/-! ### Step 4: the exception -/

/-- The non-zero vectors of the plane. -/
abbrev Vec (F : Type*) [Field F] := {v : Fin 2 → F // v ≠ 0}

/-- The permutation that `g` makes of the non-zero vectors. -/
def perm (F : Type*) [Field F] : GL (Fin 2) F →* Equiv.Perm (Vec F) :=
  MonoidHom.toHomPerm
    { toFun := fun g v => ⟨g.1 *ᵥ v.1, fun h => v.2 (by
        have := congrArg (g⁻¹.1 *ᵥ ·) h
        simpa [mulVec_mulVec, ← Units.val_mul] using this)⟩
      map_one' := by funext v; exact Subtype.ext (one_mulVec _)
      map_mul' := fun g h => by funext v; exact Subtype.ext (mulVec_mulVec v.1 g.1 h.1).symm }

lemma perm_apply (g : GL (Fin 2) F) (v : Vec F) : (perm F g v).1 = g.1 *ᵥ v.1 := rfl

/-- The matrix that exchanges `e₁` and `e₂`. -/
def exch (F : Type*) [Field F] : GL (Fin 2) F where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The three vectors `e₁`, `e₂`, `e₁ + e₂`. -/
def e₁ : Vec F := ⟨![1, 0], fun h => one_ne_zero (congrFun h 0)⟩
def e₂ : Vec F := ⟨![0, 1], fun h => one_ne_zero (congrFun h 1)⟩
def e₃ : Vec F := ⟨![1, 1], fun h => one_ne_zero (congrFun h 0)⟩

lemma e₁_ne_e₂ : (e₁ : Vec F) ≠ e₂ := fun h =>
  one_ne_zero (congrFun (congrArg Subtype.val h) 0)

/-- Part (b), with the three vectors named. -/
theorem exception (hF : Nat.card F = 2) [Fintype (Vec F)] [DecidableEq (Vec F)] :
    (∀ g : GL (Fin 2) F, det g.1 = 1) ∧
    (∀ v : Vec F, v = e₁ ∨ v = e₂ ∨ v = e₃) ∧ Fintype.card (Vec F) = 3 ∧
    Function.Surjective (Equiv.Perm.sign.comp (perm F)) := by
  have two : ∀ x : F, x ≠ 0 → x = 1 := by
    obtain ⟨y, _, hy⟩ := (Nat.card_eq_two_iff' (0 : F)).1 hF
    intro x hx
    rw [hy x hx, hy 1 one_ne_zero]
  have three : ∀ v : Vec F, v = e₁ ∨ v = e₂ ∨ v = e₃ := by
    rintro ⟨v, hv⟩
    by_cases h0 : v 0 = 0 <;> by_cases h1 : v 1 = 0
    · exact (hv (by ext i; fin_cases i <;> simp [h0, h1])).elim
    · exact .inr (.inl (Subtype.ext (by ext i; fin_cases i <;> simp [e₂, h0, two _ h1])))
    · exact .inl (Subtype.ext (by ext i; fin_cases i <;> simp [e₁, h1, two _ h0]))
    · exact .inr (.inr (Subtype.ext (by ext i; fin_cases i <;> simp [e₃, two _ h0, two _ h1])))
  have n13 : (e₁ : Vec F) ≠ e₃ := fun h =>
    zero_ne_one (congrFun (congrArg Subtype.val h) 1)
  have n23 : (e₂ : Vec F) ≠ e₃ := fun h =>
    zero_ne_one (congrFun (congrArg Subtype.val h) 0)
  -- The exchange of `e₁` and `e₂` fixes `e₁ + e₂`, so it is a transposition.
  have sgn : Equiv.Perm.sign (perm F (exch F)) = -1 := by
    have : perm F (exch F) = Equiv.swap e₁ e₂ := by
      ext1 v
      rcases three v with rfl | rfl | rfl
      · rw [Equiv.swap_apply_left]
        exact Subtype.ext (by rw [perm_apply]; ext i; fin_cases i <;> simp [exch, e₁, e₂])
      · rw [Equiv.swap_apply_right]
        exact Subtype.ext (by rw [perm_apply]; ext i; fin_cases i <;> simp [exch, e₁, e₂])
      · rw [Equiv.swap_apply_of_ne_of_ne n13.symm n23.symm]
        exact Subtype.ext (by rw [perm_apply]; ext i; fin_cases i <;> simp [exch, e₃])
    rw [this, Equiv.Perm.sign_swap e₁_ne_e₂]
  refine ⟨fun g => two _ (GeneralLinearGroup.det g).ne_zero, three, ?_, fun u => ?_⟩
  · have : (Finset.univ : Finset (Vec F)) = {e₁, e₂, e₃} := by
      ext v; simpa using three v
    rw [← Finset.card_univ, this, Finset.card_eq_three]
    exact ⟨_, _, _, e₁_ne_e₂, n13, n23, rfl⟩
  · rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · exact ⟨exch F, sgn⟩

open Classical in
/-- Certifies `grp.invertible.abelian-image.proof`. (a) For `n ≥ 1`, if `n ≠ 2` or `F` has more than
two elements, every homomorphism from `GL n F` to an abelian group is `ψ ∘ det` for exactly one
homomorphism `ψ`. (b) If `F` has two elements, every element of `GL 2 F` has determinant `1`, there
are three non-zero vectors, and the sign of the permutation of them maps `GL 2 F` onto `{1, -1}`. -/
theorem abelianImage (F : Type*) [Field F] :
    (∀ (n : ℕ), 1 ≤ n → (n ≠ 2 ∨ 2 < ENat.card F) →
      ∀ (A : Type*) [CommGroup A] (φ : GL (Fin n) F →* A),
        ∃! ψ : Fˣ →* A, ∀ g, φ g = ψ (GeneralLinearGroup.det g)) ∧
    (Nat.card F = 2 → ∀ [Fintype (Vec F)],
      (∀ g : GL (Fin 2) F, det g.1 = 1) ∧ Fintype.card (Vec F) = 3 ∧
      ∃ σ : GL (Fin 2) F →* ℤˣ, (∀ g, σ g = Equiv.Perm.sign (perm F g)) ∧
        Function.Surjective σ) :=
  ⟨fun _ hn hF _ _ φ => through_det hn hF φ, fun hF _ =>
    have h := exception hF
    ⟨h.1, h.2.2.1, _, fun _ => rfl, h.2.2.2⟩⟩

end Arche.Lessons.Next.N11Invertible.AbelianImage
