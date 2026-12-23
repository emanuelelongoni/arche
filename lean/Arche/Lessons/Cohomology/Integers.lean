import Mathlib
noncomputable section
namespace Arche.Lessons.Cohomology.Integers

abbrev QZ := ℚ ⧸ (Int.castAddHom ℚ).range
abbrev π := QuotientAddGroup.mk' (Int.castAddHom ℚ).range
variable {G : Type*} [Group G] [Fintype G]

lemma vanish {A : Type*} [AddCommGroup A] [Module.IsTorsionFree ℕ A]
    (f : Additive G →+ A) : f = 0 := by
  apply DFunLike.ext; intro x
  have h := congrArg f (show Fintype.card G • x = 0 from
    congrArg Additive.ofMul pow_card_eq_one)
  rw [map_nsmul, map_zero] at h
  exact (smul_eq_zero.mp h).resolve_left Fintype.card_ne_zero

def Z (G : Type*) [Group G] : AddSubgroup (G → G → ℤ) where
  carrier := {f | ∀ x y z, f x y + f (x*y) z = f y z + f x (y*z)}
  zero_mem' := by simp
  add_mem' := by
    intro f g h k x y z
    simp only [Pi.add_apply]
    linarith [h x y z, k x y z]
  neg_mem' := by
    intro f h x y z
    simp only [Pi.neg_apply]
    linarith [h x y z]

def d : (G → ℤ) →+ Z G where
  toFun b := ⟨fun x y => b x + b y - b (x*y), by
    intro x y z
    simp only [mul_assoc]
    abel⟩
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp; abel

abbrev H (G : Type*) [Group G] := Z G ⧸ (d (G := G)).range
abbrev q := QuotientAddGroup.mk' (d (G := G)).range

-- Exactness on rational one-cochains
lemma unique (b c : G → ℚ)
    (h : ∀ x y, b x + b y - b (x*y) = c x + c y - c (x*y)) : b = c := by
  let f : Additive G →+ ℚ := AddMonoidHom.mk' (fun x => b x.toMul - c x.toMul)
    (by intro x y; change b (x.toMul*y.toMul) - c (x.toMul*y.toMul) = _
        linarith [h x.toMul y.toMul])
  funext x
  exact sub_eq_zero.mp (DFunLike.congr_fun (vanish f) (Additive.ofMul x))

lemma primitive (f : Z G) :
    ∃ b : G → ℚ, ∀ x y, b x + b y - b (x*y) = (f.val x y : ℚ) := by
  have hn : (Fintype.card G : ℚ) ≠ 0 := by positivity
  refine ⟨fun x => (∑ z, (f.val x z : ℚ)) / Fintype.card G, fun x y => ?_⟩
  have e := Equiv.sum_comp (Equiv.mulLeft y) (fun z => (f.val x z : ℚ))
  simp only [Equiv.coe_mulLeft] at e
  rw [← add_div, ← sub_div, div_eq_iff hn, ← e, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, mul_comm, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro z _
  have t := f.property x y z
  exact_mod_cast (show f.val x (y*z) + f.val y z - f.val (x*y) z = f.val x y by omega)

-- Lift a character and take the integral differential.
omit [Fintype G] in
lemma liftChar (χ : Additive G →+ QZ) :
    ∃ f : Z G, ∃ b : G → ℚ, (∀ x, π (b x) = χ (.ofMul x)) ∧
      ∀ x y, b x + b y - b (x*y) = (f.val x y : ℚ) := by
  choose b hb using fun x : G => QuotientAddGroup.mk'_surjective
    (Int.castAddHom ℚ).range (χ (.ofMul x))
  have h (x y : G) : ∃ n : ℤ, (n : ℚ) = b x + b y - b (x*y) := by
    apply (QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range) _).mp
    change π _ = 0
    rw [map_sub, map_add, hb, hb, hb, ← map_add]
    exact sub_self _
  choose f hf using h
  refine ⟨⟨f, ?_⟩, b, hb, fun x y => (hf x y).symm⟩
  intro x y z
  apply Rat.intCast_injective
  simp only [Int.cast_add, hf, mul_assoc]
  abel


def b (f : Z G) := (primitive f).choose
lemma db (f : Z G)  : ∀ x y, b f x + b f y - b f (x*y) = (f.val x y : ℚ) := (primitive f).choose_spec

def charMap : Z G →+ (Additive G →+ QZ) where
  toFun f := AddMonoidHom.mk' (fun x => π (b f x.toMul)) (by
    intro x y
    apply Eq.symm
    rw [← map_add, ← sub_eq_zero, ← map_sub]
    change π (b f x.toMul + b f y.toMul - b f (x.toMul*y.toMul)) = 0
    rw [db]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩)
  map_zero' := by
    have e : b (0 : Z G) = 0 := unique _ _ (by intro x y; rw [db]; simp)
    apply DFunLike.ext
    intro x
    change π (b (0 : Z G) x.toMul) = 0
    simp [e]
  map_add' f g := by
    have e : b (f+g) = fun x => b f x + b g x := unique _ _ (by
      intro x y
      rw [db]
      simp only [AddSubgroup.coe_add, Pi.add_apply, Int.cast_add, ← db]
      abel)
    apply DFunLike.ext
    intro x
    change π (b (f+g) x.toMul) = _ + _
    rw [e, map_add]
    rfl

lemma exactness (f : Z G) : charMap f = 0 ↔ f ∈ d.range := by
  constructor
  · intro h
    have hz (x : G) : ∃ n : ℤ, (n : ℚ) = b f x :=
      (QuotientAddGroup.eq_zero_iff (N := (Int.castAddHom ℚ).range) _).mp
        (DFunLike.congr_fun h (.ofMul x))
    choose c hc using hz
    refine ⟨c, ?_⟩
    ext x y
    change c x + c y - c (x*y) = _
    apply Rat.intCast_injective
    rw [Int.cast_sub, Int.cast_add, hc, hc, hc, db]
  · rintro ⟨c,rfl⟩
    have e : b (d c) = fun x => (c x : ℚ) := unique _ _ (by
      intro x y
      rw [db, ← Int.cast_add, ← Int.cast_sub]
      rfl)
    apply DFunLike.ext
    intro x
    change π (b (d c) x.toMul) = 0
    rw [e]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩

/-- x.grp.cohomology.integers.solution. The equivalence sends a character to
the class of the differential of any rational lift. -/
theorem integers (G : Type*) [Group G] [Fintype G] :
    (∀ f : Additive G →+ ℤ, f = 0) ∧ Nonempty ((Additive G →+ QZ) ≃+ H G) := by
  refine ⟨vanish, ?_⟩
  let L : H G →+ (Additive G →+ QZ) := QuotientAddGroup.lift d.range charMap
    (fun f hf => (exactness f).mpr hf)
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨f,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact fun h => (QuotientAddGroup.eq_zero_iff _).mpr ((exactness f).mp h)
  have sur : Function.Surjective L := by
    intro χ
    obtain ⟨f,c,hc,h⟩ := liftChar χ
    have e := unique (b f) c (fun x y => (db f x y).trans (h x y).symm)
    refine ⟨q f, DFunLike.ext _ _ fun x => ?_⟩
    change π (b f x.toMul) = χ x
    rw [e]
    exact hc _
  exact ⟨(AddEquiv.ofBijective L ⟨inj,sur⟩).symm⟩
