import Arche.Developments.AroundTheLamp.Claim2
import Arche.Developments.AroundTheLamp.Claim4

set_option autoImplicit false

namespace Arche.Developments.PaperRings.Claim5

open TopologicalSpace Arche.Lessons.Sheaves
open Arche.Developments.AroundTheLamp
open Claim4 (Plane polar S)

/-!
Certificate for the claim `m5` of `dev.top.choices.classes.paper-rings`, stated in the problem
"The sum of two problems". Directions are the elements of `AddCircle 360`, the group `ℝ / 360 ℤ`.
The group `H (Turns X) U 1` is the first cohomology group of the cover `U` with values in the sheaf
of the functions to the whole numbers that are constant near each point, `Z1 (Turns X) U` is the
group of its cocycles, and `cls _ U f` is the class of `f`. The three sectors `S 0`, `S 1`, `S 2` of
the plane without `0` are those of the certificate for the lamp.
-/

/-- The group of directions: numbers of degrees up to whole turns. -/
abbrev Directions : Type := AddCircle (360 : ℝ)

/-- The sheaf of the functions to the whole numbers that are constant near each point. -/
abbrev Turns (X : Type) [TopologicalSpace X] : Presheaf X := constantSheaf X ℤ

section General
variable {X : Type} [TopologicalSpace X] {m : ℕ} {U : Fin m → Opens X}

/-- The functions `g i` on the sets `U i` are continuous real lifts of `h`: the number `g i x` has
the direction `h x`. -/
def Lifts (U : Fin m → Opens X) (h : C(X, Directions)) (g : ∀ i, C(U i, ℝ)) : Prop :=
  ∀ i (x : U i), (g i x : Directions) = h x

/-- The cocycle `f` consists of the differences of the functions `g i`, divided by 360. -/
def Differences (g : ∀ i, C(U i, ℝ)) (f : Z1 (Turns X) U) : Prop :=
  ∀ i j (x : ↥(U i ⊓ U j)), ((f.1 i j).1 x : ℝ) = (g j ⟨x, x.2.2⟩ - g i ⟨x, x.2.1⟩) / 360

/-- `h` as a section over the whole space. -/
def sect (h : C(X, Directions)) : (continuousSheaf X Directions).sec ⊤ :=
  ⟨fun x => h x.1, h.continuous.comp continuous_subtypeVal⟩

/-- Continuous functions as sections. -/
def sects (g : ∀ i, C(U i, ℝ)) (i : Fin m) : (continuousSheaf X ℝ).sec (U i) :=
  ⟨g i, (g i).continuous⟩

theorem Lifts.exact {h : C(X, Directions)} {g : ∀ i, C(U i, ℝ)} (hg : Lifts U h g) :
    Exact.Lifts (Claim2.direction X) U (sect h) (sects g) := fun i =>
  Subtype.ext (funext fun x => hg i x)

theorem compares_iff {g : ∀ i, C(U i, ℝ)} {f : Z1 (Turns X) U} :
    Exact.Compares (Claim2.turns X) (sects g) f ↔ Differences g f := by
  have key (a b : ℝ) : 360 * a = b ↔ a = b / 360 := by
    rw [eq_div_iff (by norm_num), mul_comm]
  constructor
  · intro h i j x
    exact (key _ _).1 (congrFun (congrArg Subtype.val (h i j)) x)
  · intro h i j
    exact Subtype.ext (funext fun x => (key _ _).2 (h i j x))

/-- The differences of lifts, in whole turns, are exactly one cocycle. -/
theorem exists_differences {h : C(X, Directions)} {g : ∀ i, C(U i, ℝ)} (hg : Lifts U h g) :
    ∃! f : Z1 (Turns X) U, Differences g f := by
  obtain ⟨f, hf, hf'⟩ := Exact.exists_cocycle (functions_isSheaf _) (functions_isSheaf _)
    (functions_isSheaf _) (Claim2.exact X) hg.exact
  exact ⟨f, compares_iff.1 hf, fun f' h' => hf' f' (compares_iff.2 h')⟩

/-- The class does not depend on the lifts. -/
theorem class_eq {h : C(X, Directions)} {g g' : ∀ i, C(U i, ℝ)} (hg : Lifts U h g)
    (hg' : Lifts U h g') {f f' : Z1 (Turns X) U} (hf : Differences g f) (hf' : Differences g' f') :
    cls _ U f' = cls _ U f :=
  Exact.class_eq (functions_isSheaf _) (functions_isSheaf _) (functions_isSheaf _)
    (Claim2.exact X) hg.exact hg'.exact (compares_iff.2 hf) (compares_iff.2 hf')

/-- There is exactly one class of all lifts of `h`. -/
theorem existsUnique_class {h : C(X, Directions)} (H : ∃ g, Lifts U h g) :
    ∃! c : Arche.Lessons.Sheaves.H (Turns X) U 1,
      ∀ g f, Lifts U h g → Differences g f → cls _ U f = c := by
  obtain ⟨g, hg⟩ := H
  obtain ⟨f, hf, -⟩ := exists_differences hg
  exact ⟨cls _ U f, fun g' f' hg' hf' => class_eq hg hg' hf hf', fun c hc => (hc g f hg hf).symm⟩

theorem Lifts.add {h h' : C(X, Directions)} {g g' : ∀ i, C(U i, ℝ)} (hg : Lifts U h g)
    (hg' : Lifts U h' g') : Lifts U (h + h') (g + g') := fun i x =>
  (AddCircle.coe_add _ _ _).trans (congrArg₂ (· + ·) (hg i x) (hg' i x))

theorem Differences.add {g g' : ∀ i, C(U i, ℝ)} {f f' : Z1 (Turns X) U} (hf : Differences g f)
    (hf' : Differences g' f') : Differences (g + g') (f + f') := fun i j x => by
  have e : ((f + f').1 i j).1 x = (f.1 i j).1 x + (f'.1 i j).1 x := rfl
  rw [e, Int.cast_add, hf, hf']
  simp only [Pi.add_apply, add_apply]
  ring

theorem Lifts.zsmul {h : C(X, Directions)} {g : ∀ i, C(U i, ℝ)} (hg : Lifts U h g) (n : ℤ) :
    Lifts U (n • h) (n • g) := fun i x =>
  (AddCircle.coe_zsmul _).trans (congrArg (n • ·) (hg i x))

theorem Differences.zsmul {g : ∀ i, C(U i, ℝ)} {f : Z1 (Turns X) U} (hf : Differences g f)
    (n : ℤ) : Differences (n • g) (n • f) := fun i j x => by
  have e : ((n • f).1 i j).1 x = n • (f.1 i j).1 x := by
    let ev : Z1 (Turns X) U →+ ℤ := AddMonoidHom.mk' (fun f => (f.1 i j).1 x) fun _ _ => rfl
    exact map_zsmul ev n f
  rw [e, smul_eq_mul, Int.cast_mul, hf]
  have v (k) (y : U k) : (n • g) k y = n * g k y := zsmul_eq_mul (g k y) n
  rw [v, v]
  ring

/-- If the class is not 0, there is no continuous real function on the whole space with the
directions `h`. -/
theorem no_lift {h : C(X, Directions)} {g : ∀ i, C(U i, ℝ)} (hg : Lifts U h g)
    {f : Z1 (Turns X) U} (hf : Differences g f) (hc : cls _ U f ≠ 0) :
    ¬∃ t : C(X, ℝ), ∀ x, (t x : Directions) = h x := by
  rintro ⟨t, ht⟩
  let s (i : Fin m) : C(U i, ℝ) := t.restrict (U i : Set X)
  have hs : Differences s (0 : Z1 (Turns X) U) := fun i j x => by
    change ((0 : ℤ) : ℝ) = (t x - t x) / 360
    simp
  exact hc ((class_eq (g := s) (fun i x => ht x) hg hs hf).trans (map_zero _))

end General

/-! ### The powers of `z` -/

theorem zpow_ne (z : Plane) (n : ℤ) : z.1 ^ n ≠ 0 := zpow_ne_zero n z.2

theorem polar_zpow (r t : ℝ) (n : ℤ) : polar r t ^ n = polar (r ^ n) (n * t) := by
  rw [polar, polar, mul_zpow, ← Complex.exp_intCast_mul]
  push_cast
  congr 2
  ring

/-- The direction of `z ^ n` is `n` times the direction of `z`. -/
theorem dir_zpow (z : Plane) (n : ℤ) : Claim4.dir (z.1 ^ n) = n • Claim4.dir z.1 := by
  obtain ⟨t, -, h⟩ := Claim4.exists_polar 0 z
  have hr := norm_pos_iff.2 z.2
  rw [h, polar_zpow, Claim4.dir_polar (zpow_pos hr n), Claim4.dir_polar hr, ← AddCircle.coe_zsmul,
    zsmul_eq_mul]

theorem dir_continuous : Continuous fun z : Plane => Claim4.dir z.1 := by
  have h := (Claim4.powDirection 1).2.comp
    (continuous_id.subtype_mk fun z : Plane => (trivial : z ∈ (⊤ : Opens Plane)))
  refine h.congr fun z => ?_
  change Claim4.dir (z.1 ^ 1) = _
  rw [pow_one]

/-- The continuous function `z ↦` direction of `z ^ n` on the plane without `0`. -/
noncomputable def powDir (n : ℤ) : C(Plane, Directions) where
  toFun z := Claim4.dir (z.1 ^ n)
  continuous_toFun := (dir_continuous.zsmul n).congr fun z => (dir_zpow z n).symm

theorem powDir_eq (n : ℤ) : powDir n = n • powDir 1 := by
  ext z
  change Claim4.dir (z.1 ^ n) = n • Claim4.dir (z.1 ^ (1 : ℤ))
  rw [dir_zpow, zpow_one]

theorem exists_lifts_one : ∃ g, Lifts S (powDir 1) g := by
  obtain ⟨g, hg⟩ := Claim4.exists_lifts 1
  refine ⟨fun i => ⟨(g i).1, (g i).2⟩, fun i x => ?_⟩
  refine (congrFun (congrArg Subtype.val (hg i)) x).trans ?_
  change Claim4.dir (x.1.1 ^ 1) = Claim4.dir (x.1.1 ^ (1 : ℤ))
  rw [pow_one, zpow_one]

/-- For the direction of `z` the isomorphism of the certificate for the lamp gives `-1`. -/
theorem iso_one {g : ∀ i, C(S i, ℝ)} (hg : Lifts S (powDir 1) g) {f : Z1 (Turns Plane) S}
    (hf : Differences g f) : Claim4.iso (cls _ S f) = -1 := by
  have h1 : sect (powDir 1) = Claim4.powDirection 1 := Subtype.ext (funext fun z => by
    change Claim4.dir (z.1.1 ^ (1 : ℤ)) = Claim4.dir (z.1.1 ^ 1)
    rw [pow_one, zpow_one])
  have h2 : Exact.Lifts Claim4.direction S (Claim4.powDirection 1) (sects g) := h1 ▸ hg.exact
  have h3 : Exact.Compares Claim4.turns (sects g) f := compares_iff.2 hf
  exact (Claim4.iso_cls f).trans (Claim4.number_pow 1 h2 h3)

/-- The claim `m5`. -/
theorem certificate :
    -- Let `U` be a finite family of open sets of `X` (a cover, for example).
    (∀ (X : Type) [TopologicalSpace X] (m : ℕ) (U : Fin m → Opens X),
      -- for `h` with lifts over the sets: the differences of any lifts are exactly one cocycle, and
      -- all lifts give the same class
      (∀ h : C(X, Directions), (∃ g, Lifts U h g) →
        (∀ g, Lifts U h g → ∃! f : Z1 (Turns X) U, Differences g f) ∧
        ∃! c : Arche.Lessons.Sheaves.H (Turns X) U 1,
          ∀ g f, Lifts U h g → Differences g f → cls _ U f = c) ∧
      -- if `h` and `h'` have lifts, so has `h + h'`, and its class is the sum of the two classes
      ∀ h h' : C(X, Directions), (∃ g, Lifts U h g) → (∃ g', Lifts U h' g') →
        (∃ g'', Lifts U (h + h') g'') ∧
        ∀ g g' g'' f f' f'', Lifts U h g → Lifts U h' g' → Lifts U (h + h') g'' →
          Differences g f → Differences g' f' → Differences g'' f'' →
          cls _ U f'' = cls _ U f + cls _ U f') ∧
    -- the three sectors cover the plane without 0
    (⨆ k, S k = ⊤) ∧
    -- `powDir n` is the direction of `z ^ n`: `z ^ n = r e^{it}` with `r > 0` has the direction `t`
    (∀ (n : ℤ) (z : Plane) (t : ℝ), z.1 ^ n = polar ‖z.1 ^ n‖ t →
      powDir n z = (t : Directions)) ∧
    -- the direction of `z ^ n` has lifts over the sectors, and its class is `n` times the class of
    -- the direction of `z`
    (∀ n : ℤ, (∃ g, Lifts S (powDir n) g) ∧
      ∀ g₁ g f₁ f, Lifts S (powDir 1) g₁ → Lifts S (powDir n) g →
        Differences g₁ f₁ → Differences g f →
        cls (Turns Plane) S f = n • cls (Turns Plane) S f₁) ∧
    -- the first cohomology group of this cover is the group of the whole numbers, and there the
    -- direction of `z ^ n` has the class `-n`; so different `n` have different classes
    (∃ Φ : Arche.Lessons.Sheaves.H (Turns Plane) S 1 ≃+ ℤ,
      ∀ (n : ℤ) g f, Lifts S (powDir n) g → Differences g f → Φ (cls _ S f) = -n) ∧
    -- for `n ≠ 0` there is no continuous angle of `z ^ n` on the whole plane without 0
    ∀ n : ℤ, n ≠ 0 → ¬∃ g : Plane → ℝ, Continuous g ∧
      ∀ z : Plane, z.1 ^ n = polar ‖z.1 ^ n‖ (g z) := by
  have dirs (n : ℤ) (z : Plane) (t : ℝ) (h : z.1 ^ n = polar ‖z.1 ^ n‖ t) :
      powDir n z = (t : Directions) := by
    change Claim4.dir (z.1 ^ n) = _
    rw [h]
    exact Claim4.dir_polar (norm_pos_iff.2 (zpow_ne z n)) t
  have lifts (n : ℤ) : ∃ g, Lifts S (powDir n) g :=
    exists_lifts_one.imp' (n • ·) fun g hg => powDir_eq n ▸ hg.zsmul n
  have mult (n : ℤ) (g₁ g) (f₁ f : Z1 (Turns Plane) S) (h₁ : Lifts S (powDir 1) g₁)
      (h : Lifts S (powDir n) g) (d₁ : Differences g₁ f₁) (d : Differences g f) :
      cls (Turns Plane) S f = n • cls (Turns Plane) S f₁ := by
    rw [← map_zsmul]
    exact class_eq (powDir_eq n ▸ h₁.zsmul n) h (d₁.zsmul n) d
  have value (n : ℤ) (g) (f : Z1 (Turns Plane) S) (h : Lifts S (powDir n) g)
      (d : Differences g f) : Claim4.iso (cls _ S f) = -n := by
    obtain ⟨g₁, h₁⟩ := exists_lifts_one
    obtain ⟨f₁, d₁, -⟩ := exists_differences h₁
    rw [mult n g₁ g f₁ f h₁ h d₁ d, map_zsmul, iso_one h₁ d₁, smul_eq_mul, mul_neg_one]
  refine ⟨fun X _ m U => ⟨fun h H => ⟨fun g hg => exists_differences hg, existsUnique_class H⟩,
    fun h h' ⟨g, hg⟩ ⟨g', hg'⟩ => ⟨⟨g + g', hg.add hg'⟩, ?_⟩⟩, Claim4.cover, dirs,
    fun n => ⟨lifts n, mult n⟩, ⟨Claim4.iso, value⟩, fun n hn => ?_⟩
  · intro g g' g'' f f' f'' hg hg' hg'' hf hf' hf''
    rw [← map_add]
    exact class_eq (hg.add hg') hg'' (hf.add hf') hf''
  · rintro ⟨t, ht, e⟩
    obtain ⟨g, hg⟩ := lifts n
    obtain ⟨f, hf, -⟩ := exists_differences hg
    refine no_lift hg hf (fun h0 => hn ?_) ⟨⟨t, ht⟩, fun z => (dirs n z (t z) (e z)).symm⟩
    have := value n g f hg hf
    rw [h0, map_zero] at this
    omega

end Arche.Developments.PaperRings.Claim5
