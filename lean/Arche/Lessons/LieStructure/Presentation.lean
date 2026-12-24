import Arche.Lessons.LieStructure.Triangular

/-! Lie algebras with generators and relations, and steps 2 to 4 of
`ring.lie-structure.serre.proof`: in the algebra with Serre's relations the `h_i` are linearly
independent. -/
namespace Arche.Lessons.LieStructure.Presentation
open Module LieAlgebra LieAlgebras.Sl2 Triangular
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section
/-- The names of the `3r` generators. -/
inductive Gen (ι : Type)
  | e : ι → Gen ι
  | f : ι → Gen ι
  | h : ι → Gen ι

variable {ι : Type}

/-- The free Lie algebra on the generators. -/
abbrev Free (ι : Type) := FreeLieAlgebra ℂ (Gen ι)
abbrev of (x : Gen ι) : Free ι := FreeLieAlgebra.of ℂ x

/-- Relations 1 to 3, as elements that become 0. -/
def rel3 (C : ι → ι → ℤ) : Set (Free ι) :=
  {x : Free ι | (∃ i j : ι, x = ⁅of (.h i), of (.h j)⁆) ∨ (∃ i : ι, x = ⁅of (.e i), of (.f i)⁆ - of (.h i)) ∨
    (∃ i j : ι, i ≠ j ∧ x = ⁅of (.e i), of (.f j)⁆) ∨
    (∃ i j : ι, x = ⁅of (.h j), of (.e i)⁆ - (C i j : ℂ) • of (.e i)) ∨
    ∃ i j : ι, x = ⁅of (.h j), of (.f i)⁆ - (-(C i j : ℂ)) • of (.f i)}

/-- Relation 4: `(ad e_j)^(1 - a_ij) e_i = 0` and `(ad f_j)^(1 - a_ij) f_i = 0` for `i ≠ j`. -/
def rel4 (C : ι → ι → ℤ) : Set (Free ι) :=
  {x : Free ι | ∃ i j : ι, i ≠ j ∧ (x = (ad ℂ (Free ι) (of (.e j)) ^ (1 - C i j).toNat) (of (.e i)) ∨
    x = (ad ℂ (Free ι) (of (.f j)) ^ (1 - C i j).toNat) (of (.f i)))}

/-- The Lie algebra with the given relations. -/
abbrev Pres (R : Set (Free ι)) := Free ι ⧸ (LieSubmodule.lieSpan ℂ (Free ι) R : LieIdeal ℂ (Free ι))

/-- The algebra `L̃` with the relations 1 to 3. -/
abbrev Tilde (C : ι → ι → ℤ) := Pres (rel3 C)
/-- Serre's algebra: the generators `e_i`, `f_i`, `h_i` and the relations 1 to 4. -/
abbrev Serre (C : ι → ι → ℤ) := Pres (rel3 C ∪ rel4 C)

/-- The class of a generator. -/
def cl (R : Set (Free ι)) (x : Gen ι) : Pres R := LieSubmodule.Quotient.mk (of x)

section Universal
variable {R : Set (Free ι)} {M : Type*} [LieRing M] [LieAlgebra ℂ M]

/-- The map to the quotient. -/
def proj (R : Set (Free ι)) : Free ι →ₗ⁅ℂ⁆ Pres R :=
  { (LieSubmodule.toSubmodule (LieSubmodule.lieSpan ℂ (Free ι) R)).mkQ with
    map_lie' := rfl }

lemma proj_zero {x : Free ι} (hx : x ∈ R) : proj R x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero _).mpr (LieSubmodule.subset_lieSpan hx)

/-- Elements that satisfy the relations are the images of the generators under a homomorphism. -/
theorem lift (F : Free ι →ₗ⁅ℂ⁆ M) (hF : ∀ x ∈ R, F x = 0) :
    ∃ T : Pres R →ₗ⁅ℂ⁆ M, ∀ x, T (proj R x) = F x := by
  have le : LieSubmodule.lieSpan ℂ (Free ι) R ≤ F.ker :=
    LieSubmodule.lieSpan_le.mpr fun x hx => (LieHom.mem_ker (f := F) (x := x)).mpr (hF x hx)
  refine ⟨{ (LieSubmodule.toSubmodule (LieSubmodule.lieSpan ℂ (Free ι) R)).liftQ (F : Free ι →ₗ[ℂ] M)
      fun x hx => LieHom.mem_ker.mp (le hx) with
    map_lie' := by
      intro x y
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      exact F.map_lie x y }, fun x => rfl⟩

lemma free_gen (S : LieSubalgebra ℂ (Free ι)) (hS : ∀ x, of x ∈ S) : S = ⊤ := by
  let T : Free ι →ₗ⁅ℂ⁆ S := FreeLieAlgebra.lift ℂ fun x => ⟨of x, hS x⟩
  have : S.incl.comp T = LieHom.id := FreeLieAlgebra.hom_ext fun x => by
    change ((T (of x) : S) : Free ι) = of x
    rw [FreeLieAlgebra.lift_of_apply]
  rw [eq_top_iff]
  intro x _
  have := LieHom.congr_fun this x
  change ((T x : S) : Free ι) = x at this
  rw [← this]; exact (T x).2

lemma map_ad_pow {A : Type*} [LieRing A] [LieAlgebra ℂ A] (T : A →ₗ⁅ℂ⁆ M) (x y : A) (n : ℕ) :
    T ((ad ℂ A x ^ n) y) = (ad ℂ M (T x) ^ n) (T y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ad_apply, ad_apply,
      LieHom.map_lie, ih]
end Universal

section Relations
variable {C : ι → ι → ℤ}

/-- The generators of an algebra with at least the relations 1 to 3. -/
lemma rel_pres {R : Set (Free ι)} (hR : rel3 C ⊆ R) :
    Rel C (fun i => proj R (of (.e i))) (fun i => proj R (of (.f i))) (fun i => proj R (of (.h i))) := by
  have z {x : Free ι} (hx : x ∈ rel3 C) := proj_zero (hR hx)
  have ef (i : ι) : ⁅proj R (of (.e i)), proj R (of (.f i))⁆ = proj R (of (.h i)) := by
    have := z (Or.inr (Or.inl ⟨i, rfl⟩))
    rwa [map_sub, LieHom.map_lie, sub_eq_zero] at this
  refine ⟨fun i j => ?_, ef, fun i j ij => ?_, fun i j => ?_, fun i j => ?_, fun S hS => ?_⟩
  · rw [← LieHom.map_lie]; exact z (Or.inl ⟨i, j, rfl⟩)
  · rw [← LieHom.map_lie]; exact z (Or.inr (Or.inr (Or.inl ⟨i, j, ij, rfl⟩)))
  · have := z (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, j, rfl⟩))))
    rwa [map_sub, LieHom.map_lie, map_smul, sub_eq_zero] at this
  · have := z (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, rfl⟩))))
    rwa [map_sub, LieHom.map_lie, map_smul, sub_eq_zero] at this
  · have := free_gen (S.comap (proj R)) fun x => by
      cases x with
      | e i => exact (hS i).1
      | f i => exact (hS i).2
      | h i =>
        change proj R (of (.h i)) ∈ S
        rw [← ef]; exact S.lie_mem (hS i).1 (hS i).2
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have m : y ∈ S.comap (proj R) := by rw [this]; trivial
    exact m

/-- Relation 4 for elements of a Lie algebra. -/
def Rel4 {G : Type*} [LieRing G] [LieAlgebra ℂ G] (C : ι → ι → ℤ) (e f : ι → G) : Prop :=
  ∀ i j, i ≠ j → (ad ℂ G (e j) ^ (1 - C i j).toNat) (e i) = 0 ∧
    (ad ℂ G (f j) ^ (1 - C i j).toNat) (f i) = 0

lemma rel4_serre : Rel4 C (fun i => proj (rel3 C ∪ rel4 C) (of (.e i)))
    (fun i => proj (rel3 C ∪ rel4 C) (of (.f i))) := fun i j ij =>
  ⟨by rw [← map_ad_pow]; exact proj_zero (Or.inr ⟨i, j, ij, Or.inl rfl⟩),
    by rw [← map_ad_pow]; exact proj_zero (Or.inr ⟨i, j, ij, Or.inr rfl⟩)⟩

/-- Elements with the relations 1 to 3, or 1 to 4, give a homomorphism. -/
theorem lift_rel {G : Type*} [LieRing G] [LieAlgebra ℂ G] {e f h : ι → G}
    (hh : ∀ i j, ⁅h i, h j⁆ = 0) (ef : ∀ i, ⁅e i, f i⁆ = h i) (cross : ∀ i j, i ≠ j → ⁅e i, f j⁆ = 0)
    (he : ∀ i j, ⁅h j, e i⁆ = (C i j : ℂ) • e i) (hf : ∀ i j, ⁅h j, f i⁆ = (-(C i j : ℂ)) • f i) :
    (∃ T : Tilde C →ₗ⁅ℂ⁆ G, ∀ i, T (proj _ (of (.e i))) = e i ∧ T (proj _ (of (.f i))) = f i ∧
      T (proj _ (of (.h i))) = h i) ∧
    (Rel4 C e f → ∃ T : Serre C →ₗ⁅ℂ⁆ G, ∀ i, T (proj _ (of (.e i))) = e i ∧
      T (proj _ (of (.f i))) = f i ∧ T (proj _ (of (.h i))) = h i) := by
  let F : Free ι →ₗ⁅ℂ⁆ G := FreeLieAlgebra.lift ℂ fun x => match x with
    | .e i => e i
    | .f i => f i
    | .h i => h i
  have Fe (i : ι) : F (of (.e i)) = e i := FreeLieAlgebra.lift_of_apply _ _
  have Ff (i : ι) : F (of (.f i)) = f i := FreeLieAlgebra.lift_of_apply _ _
  have Fh (i : ι) : F (of (.h i)) = h i := FreeLieAlgebra.lift_of_apply _ _
  have k3 : ∀ x ∈ rel3 C, F x = 0 := by
    rintro x (⟨i, j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, ij, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩)
    · rw [LieHom.map_lie, Fh, Fh, hh]
    · rw [map_sub, LieHom.map_lie, Fe, Ff, Fh, ef, sub_self]
    · rw [LieHom.map_lie, Fe, Ff, cross i j ij]
    · rw [map_sub, LieHom.map_lie, map_smul, Fe, Fh, he, sub_self]
    · rw [map_sub, LieHom.map_lie, map_smul, Ff, Fh, hf, sub_self]
  constructor
  · obtain ⟨T, hT⟩ := lift F k3
    exact ⟨T, fun i => ⟨by rw [hT, Fe], by rw [hT, Ff], by rw [hT, Fh]⟩⟩
  · intro r4
    obtain ⟨T, hT⟩ := lift (R := rel3 C ∪ rel4 C) F (by
      rintro x (hx | ⟨i, j, ij, rfl | rfl⟩)
      · exact k3 x hx
      · rw [map_ad_pow, Fe, Fe]; exact (r4 i j ij).1
      · rw [map_ad_pow, Ff, Ff]; exact (r4 i j ij).2)
    exact ⟨T, fun i => ⟨by rw [hT, Fe], by rw [hT, Ff], by rw [hT, Fh]⟩⟩
end Relations

/-! ### Step 2: the representation on words -/
section Words
variable [DecidableEq ι] (C : ι → ι → ℤ)

/-- The space with the words as a basis. -/
abbrev V (ι : Type) := List ι →₀ ℂ
abbrev wd (w : List ι) : V ι := Finsupp.single w 1

/-- `h_j` multiplies a word by a number. -/
def hW (j : ι) : End ℂ (V ι) :=
  Finsupp.lsum ℂ fun w => LinearMap.toSpanSingleton ℂ _ ((-(wl C w j)) • wd w)
/-- `f_i` puts a letter in front. -/
def fW (i : ι) : End ℂ (V ι) :=
  Finsupp.lsum ℂ fun w => LinearMap.toSpanSingleton ℂ _ (wd (i :: w))
/-- `e_i 1 = 0` and `e_i (v_j w) = v_j e_i w + δ_ij h_i w`. -/
def eA (i : ι) : List ι → V ι
  | [] => 0
  | j :: w => fW j (eA i w) + if i = j then hW C i (wd w) else 0
def eW (i : ι) : End ℂ (V ι) :=
  Finsupp.lsum ℂ fun w => LinearMap.toSpanSingleton ℂ _ (eA C i w)

omit [DecidableEq ι] in
lemma hW_wd (j : ι) (w : List ι) : hW C j (wd w) = (-(wl C w j)) • wd w := by simp [hW]
omit [DecidableEq ι] in
lemma fW_wd (i : ι) (w : List ι) : fW i (wd w) = wd (i :: w) := by simp [fW]
lemma eW_wd (i : ι) (w : List ι) : eW C i (wd w) = eA C i w := by simp [eW]
omit [DecidableEq ι] in
lemma ext_wd {A B : End ℂ (V ι)} (h : ∀ w, A (wd w) = B (wd w)) : A = B :=
  Finsupp.lhom_ext' fun w => LinearMap.ext_ring (h w)

omit [DecidableEq ι] in
lemma wl_cons (i : ι) (w : List ι) (j : ι) : wl C (i :: w) j = C i j + wl C w j := by simp [wl, r]

omit [DecidableEq ι] in
lemma hW_fW (i j : ι) (x : V ι) : hW C j (fW i x) = fW i (hW C j x) + (-(C i j : ℂ)) • fW i x := by
  have : hW C j * fW i = fW i * hW C j + (-(C i j : ℂ)) • fW i := ext_wd fun w => by
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply]
    rw [fW_wd, hW_wd, hW_wd, map_smul, fW_wd, wl_cons]; module
  exact LinearMap.congr_fun this x

lemma hW_eA (i j : ι) (w : List ι) :
    hW C j (eA C i w) = (C i j - wl C w j) • eA C i w := by
  induction w with
  | nil => simp [eA]
  | cons k w ih =>
    rw [eA, map_add, hW_fW, ih, map_smul, wl_cons]
    by_cases ik : i = k
    · subst ik
      rw [if_pos rfl, hW_wd, map_smul, hW_wd]; module
    · rw [if_neg ik, map_zero]; module

/-- Step 2: the `h_j` are linearly independent in `L̃` if the matrix is invertible. -/
theorem indep_tilde [Fintype ι] (inv : ∀ c : ι → ℂ, (∀ i, ∑ j, c j * C i j = 0) → c = 0) :
    LinearIndependent ℂ fun j => proj (rel3 C) (of (.h j)) := by
  obtain ⟨⟨T, hT⟩, -⟩ := lift_rel (C := C) (e := eW C) (f := fW) (h := hW C)
    (fun i j => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
      refine ext_wd fun w => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hW_wd, hW_wd, map_smul, map_smul, hW_wd, hW_wd,
        smul_comm])
    (fun i => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_iff_eq_add]
      refine ext_wd fun w => ?_
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, fW_wd, eW_wd, eW_wd, eA,
        if_pos rfl, add_comm])
    (fun i j ij => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_zero]
      refine ext_wd fun w => ?_
      rw [mul_apply_eq_comp, mul_apply_eq_comp, fW_wd, eW_wd, eW_wd, eA, if_neg ij, add_zero])
    (fun i j => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_iff_eq_add]
      refine ext_wd fun w => ?_
      rw [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, eW_wd,
        hW_eA, hW_wd, map_smul, eW_wd]; module)
    (fun i j => by
      rw [LieRing.of_associative_ring_bracket, sub_eq_iff_eq_add]
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, hW_fW,
        add_comm])
  rw [Fintype.linearIndependent_iff]
  intro c hc
  refine congrFun (inv c fun i => ?_)
  have := congrArg (fun x => T x (wd [i])) hc
  simp only [map_sum, map_smul, (hT _).2.2, LinearMap.sum_apply, LinearMap.smul_apply, hW_wd,
    map_zero, LinearMap.zero_apply, smul_smul, ← Finset.sum_smul] at this
  have := (smul_eq_zero.mp this).resolve_right (Finsupp.single_ne_zero.mpr one_ne_zero)
  simp only [wl_cons, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at this
  simpa [wl] using this
end Words
end

end Arche.Lessons.LieStructure.Presentation
