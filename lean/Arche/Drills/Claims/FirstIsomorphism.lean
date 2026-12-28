import Mathlib

/-! Certificates for the claims on the page of `grp.homs.first-isomorphism`. A homomorphism that a
claim describes by a formula is stated to exist with this formula, which determines it. -/

set_option autoImplicit false

open Pointwise

namespace Arche.Drills.Claims.FirstIsomorphism

/-- `grp.homs.first-isomorphism#same-value`: for a homomorphism `f` with kernel `K`, `f a = f b`
exactly when `aK = bK`, as cosets inside `G`. -/
theorem same_value {G H : Type*} [Group G] [Group H] (f : G →* H) (a b : G) :
    f a = f b ↔ a • (f.ker : Set G) = b • (f.ker : Set G) := by
  rw [leftCoset_eq_iff, MonoidHom.mem_ker, map_mul, map_inv,
    inv_mul_eq_one]

/-- `grp.homs.first-isomorphism#lead`: `(a, b) ↦ a - b` is a homomorphism from `ℤ²` onto `ℤ`, its
kernel is the set of all `(k, k)`, two pairs with the same difference differ by some `(k, k)`, and
`ℤ²` modulo the kernel is isomorphic to `ℤ`. -/
theorem lead : ∃ f : ℤ × ℤ →+ ℤ, (∀ a b, f (a, b) = a - b) ∧ Function.Surjective f ∧
    (f.ker : Set (ℤ × ℤ)) = {p | ∃ k, p = (k, k)} ∧
    (∀ a b c d : ℤ, a - b = c - d → ∃ k, (a, b) = (c, d) + (k, k)) ∧
    Nonempty ((ℤ × ℤ) ⧸ f.ker ≃+ ℤ) := by
  let f : ℤ × ℤ →+ ℤ := AddMonoidHom.fst ℤ ℤ - AddMonoidHom.snd ℤ ℤ
  have hf : ∀ a b, f (a, b) = a - b := fun _ _ => rfl
  have hs : Function.Surjective f := fun x => ⟨(x, 0), by rw [hf]; ring⟩
  refine ⟨f, hf, hs, ?_, ?_, ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hs⟩⟩
  · ext ⟨a, b⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, hf, Set.mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun h => ⟨a, rfl, by omega⟩, fun ⟨k, h, h'⟩ => by omega⟩
  · intro a b c d h
    exact ⟨a - c, by simp only [Prod.mk_add_mk, Prod.mk.injEq]; omega⟩

/-- `grp.homs.first-isomorphism#table`, second line: for `n ≥ 1` the group `ℤ/nℤ` is isomorphic to
the group `ZMod n`, where the coset of `k` goes to the remainder of `k`; the elements of `ZMod n`
correspond to the remainders `0, …, n - 1`, and are added by taking the remainder of the sum. -/
theorem table_remainders (n : ℕ) (hn : 1 ≤ n) :
    (∃ e : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n,
      ∀ k : ℤ, ((e (QuotientAddGroup.mk k)).val : ℤ) = k % n) ∧
    Set.BijOn (ZMod.val : ZMod n → ℕ) Set.univ {r | r < n} ∧
    (∀ x y : ZMod n, (x + y).val = (x.val + y.val) % n) := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨⟨Int.quotientZMultiplesNatEquivZMod n, fun k => ?_⟩, ⟨fun x _ => ZMod.val_lt x,
    (ZMod.val_injective n).injOn, fun r hr => ⟨r, trivial, ZMod.val_cast_of_lt hr⟩⟩, ZMod.val_add⟩
  have : Int.quotientZMultiplesNatEquivZMod n (QuotientAddGroup.mk k) = (k : ZMod n) := rfl
  rw [this, ZMod.val_intCast]

/-- `grp.homs.first-isomorphism#table`, third line: `k ↦ g ^ k` is a homomorphism from `ℤ`. Its
kernel consists of the multiples of the order of `g`, or of `0` alone if the order is infinite. -/
theorem table_powers {G : Type*} [Group G] (g : G) :
    (∀ j k : ℤ, g ^ (j + k) = g ^ j * g ^ k) ∧
    (IsOfFinOrder g → 0 < orderOf g ∧ {k : ℤ | g ^ k = 1} = {k | (orderOf g : ℤ) ∣ k}) ∧
    (¬ IsOfFinOrder g → {k : ℤ | g ^ k = 1} = {0}) := by
  refine ⟨zpow_add g, fun h => ⟨h.orderOf_pos, ?_⟩, fun h => ?_⟩
  · ext k
    exact orderOf_dvd_iff_zpow_eq_one.symm
  · ext k
    rw [Set.mem_ofPred_eq, ← orderOf_dvd_iff_zpow_eq_one, orderOf_eq_zero h]
    simp

/-- `grp.homs.first-isomorphism#table`, fourth line: `z ↦ |z|` is a homomorphism from the nonzero
complex numbers to themselves, its kernel is the unit circle, and its values are the positive real
numbers. -/
theorem table_abs : ∃ f : ℂˣ →* ℂˣ, (∀ z : ℂˣ, (f z : ℂ) = (‖(z : ℂ)‖ : ℝ)) ∧
    (f.ker : Set ℂˣ) = {z : ℂˣ | ‖(z : ℂ)‖ = 1} ∧
    (f.range : Set ℂˣ) = {w : ℂˣ | ∃ r : ℝ, 0 < r ∧ (w : ℂ) = r} := by
  let f : ℂˣ →* ℂˣ :=
    Units.map ((Complex.ofRealHom : ℝ →* ℂ).comp ((normHom : ℂ →*₀ ℝ) : ℂ →* ℝ))
  have hf : ∀ z : ℂˣ, (f z : ℂ) = (‖(z : ℂ)‖ : ℝ) := fun _ => rfl
  refine ⟨f, hf, ?_, ?_⟩
  · ext z
    rw [SetLike.mem_coe, MonoidHom.mem_ker, Units.ext_iff, hf, Units.val_one, Set.mem_ofPred_eq]
    exact_mod_cast Iff.rfl
  · ext w
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨_, norm_pos_iff.2 z.ne_zero, hf z⟩
    · rintro ⟨r, hr, hw⟩
      refine ⟨w, Units.ext ?_⟩
      rw [hf, hw, Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- `grp.homs.first-isomorphism#table`, fifth line: for `n ≥ 1` the determinant on the invertible
`n × n` matrices over a field has all nonzero elements of the field as values, its kernel consists of
the matrices with determinant `1`, and the quotient by them is commutative; for `n ≥ 2` the
invertible matrices are not. -/
theorem table_det {K : Type*} [Field K] (n : ℕ) :
    (1 ≤ n → Function.Surjective
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ)) ∧
    (∀ A : Matrix.GeneralLinearGroup (Fin n) K,
      A ∈ (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker ↔
        (A : Matrix (Fin n) (Fin n) K).det = 1) ∧
    (∀ x y : Matrix.GeneralLinearGroup (Fin n) K ⧸
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker,
      x * y = y * x) ∧
    (2 ≤ n → ∃ A B : Matrix.GeneralLinearGroup (Fin n) K, A * B ≠ B * A) := by
  refine ⟨fun hn u => ?_, fun A => ?_, fun x y => ?_, fun hn => ?_⟩
  · let i : Fin n := ⟨0, hn⟩
    have hd : (Matrix.diagonal (Function.update (1 : Fin n → K) i u)).det = u := by
      rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hd ▸ u.ne_zero), Units.ext ?_⟩
    exact hd
  · rw [MonoidHom.mem_ker, Units.ext_iff]
    rfl
  · apply (QuotientGroup.kerLift_injective
      (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ))
    rw [map_mul, map_mul, mul_comm]
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection i j 1)
        (by rw [Matrix.det_transvection_of_ne i j hij]; exact one_ne_zero),
      Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.transvection j i 1)
        (by rw [Matrix.det_transvection_of_ne j i hij.symm]; exact one_ne_zero), fun h => ?_⟩
    have h2 : Matrix.transvection i j (1 : K) * Matrix.transvection j i 1 =
        Matrix.transvection j i 1 * Matrix.transvection i j 1 := congrArg Units.val h
    have h3 := congrFun (congrFun h2 i) i
    simp [Matrix.transvection, add_mul, mul_add, hij.symm] at h3

/-- `grp.homs.first-isomorphism#table`, last line: `g ↦ (x ↦ gxg⁻¹)` is a homomorphism from `G` to
its automorphisms. Its kernel is the centre, and its values are the inner automorphisms. -/
theorem table_conj (G : Type*) [Group G] : ∃ f : G →* MulAut G, (∀ g x, f g x = g * x * g⁻¹) ∧
    f.ker = Subgroup.center G ∧ (f.ker : Set G) = {g | ∀ x, g * x = x * g} ∧
    (f.range : Set (MulAut G)) = {φ | ∃ g : G, ∀ x, φ x = g * x * g⁻¹} := by
  have h : ((MulAut.conj : G →* MulAut G).ker : Set G) = {g | ∀ x, g * x = x * g} := by
    ext g
    rw [SetLike.mem_coe, MonoidHom.mem_ker, MulEquiv.ext_iff]
    simp [mul_inv_eq_iff_eq_mul]
  refine ⟨MulAut.conj, fun _ _ => rfl, ?_, h, ?_⟩
  · ext g
    rw [← SetLike.mem_coe, h, Subgroup.mem_center_iff]
    exact forall_congr' fun _ => eq_comm
  · ext φ
    exact exists_congr fun g => ⟨fun h x => by rw [← h]; rfl, fun h => MulEquiv.ext fun x => (h x).symm⟩

/-- `grp.homs.first-isomorphism#table`: the lines of the table after the first, together. -/
theorem table.{u, v, w} :
    (∀ n : ℕ, 1 ≤ n →
      (∃ e : ℤ ⧸ AddSubgroup.zmultiples (n : ℤ) ≃+ ZMod n,
        ∀ k : ℤ, ((e (QuotientAddGroup.mk k)).val : ℤ) = k % n) ∧
      Set.BijOn (ZMod.val : ZMod n → ℕ) Set.univ {r | r < n} ∧
      (∀ x y : ZMod n, (x + y).val = (x.val + y.val) % n)) ∧
    (∀ (G : Type u) [Group G] (g : G), (∀ j k : ℤ, g ^ (j + k) = g ^ j * g ^ k) ∧
      (IsOfFinOrder g → 0 < orderOf g ∧ {k : ℤ | g ^ k = 1} = {k | (orderOf g : ℤ) ∣ k}) ∧
      (¬ IsOfFinOrder g → {k : ℤ | g ^ k = 1} = {0})) ∧
    (∃ f : ℂˣ →* ℂˣ, (∀ z : ℂˣ, (f z : ℂ) = (‖(z : ℂ)‖ : ℝ)) ∧
      (f.ker : Set ℂˣ) = {z : ℂˣ | ‖(z : ℂ)‖ = 1} ∧
      (f.range : Set ℂˣ) = {w : ℂˣ | ∃ r : ℝ, 0 < r ∧ (w : ℂ) = r}) ∧
    (∀ (K : Type v) [Field K] (n : ℕ),
      (1 ≤ n → Function.Surjective
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ)) ∧
      (∀ A : Matrix.GeneralLinearGroup (Fin n) K,
        A ∈ (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker ↔
          (A : Matrix (Fin n) (Fin n) K).det = 1) ∧
      (∀ x y : Matrix.GeneralLinearGroup (Fin n) K ⧸
        (Matrix.GeneralLinearGroup.det : Matrix.GeneralLinearGroup (Fin n) K →* Kˣ).ker,
        x * y = y * x) ∧
      (2 ≤ n → ∃ A B : Matrix.GeneralLinearGroup (Fin n) K, A * B ≠ B * A)) ∧
    (∀ (G : Type w) [Group G], ∃ f : G →* MulAut G, (∀ g x, f g x = g * x * g⁻¹) ∧
      f.ker = Subgroup.center G ∧ (f.ker : Set G) = {g | ∀ x, g * x = x * g} ∧
      (f.range : Set (MulAut G)) = {φ | ∃ g : G, ∀ x, φ x = g * x * g⁻¹}) :=
  ⟨table_remainders, fun _ _ => table_powers, table_abs, fun _ _ => table_det,
    fun G _ => table_conj G⟩

/-- `grp.homs.first-isomorphism#values-are-quotients`: a group `Q` is isomorphic to the group of
values of some homomorphism on `G` exactly when it is isomorphic to a quotient of `G`. (The second
part says once more, for a target in any universe, that the values form a copy of a quotient.) If `G`
is finite, then `|G| = |K| · |im f|`; if `H` is finite, then `|im f|` divides `|H|`. -/
theorem values_are_quotients.{u, v, w} {G : Type u} [Group G] :
    (∀ (Q : Type v) [Group Q],
      (∃ (H : Type u) (_ : Group H) (f : G →* H), Nonempty (Q ≃* f.range)) ↔
        ∃ (N : Subgroup G) (_ : N.Normal), Nonempty (Q ≃* G ⧸ N)) ∧
    (∀ (H : Type w) [Group H] (f : G →* H),
      Nonempty (f.range ≃* G ⧸ f.ker) ∧
      (Finite G → Nat.card G = Nat.card f.ker * Nat.card f.range) ∧
      (Finite H → Nat.card f.range ∣ Nat.card H)) := by
  refine ⟨fun Q _ => ⟨?_, ?_⟩, fun H _ f => ⟨⟨(QuotientGroup.quotientKerEquivRange f).symm⟩,
    fun _ => ?_, fun _ => Subgroup.card_subgroup_dvd_card _⟩⟩
  · rintro ⟨H, _, f, ⟨e⟩⟩
    exact ⟨f.ker, inferInstance, ⟨e.trans (QuotientGroup.quotientKerEquivRange f).symm⟩⟩
  · rintro ⟨N, _, ⟨e⟩⟩
    refine ⟨G ⧸ N, inferInstance, QuotientGroup.mk' N, ⟨e.trans ?_⟩⟩
    exact Subgroup.topEquiv.symm.trans
      (MulEquiv.subgroupCongr (QuotientGroup.range_mk' N).symm)
  · rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker, mul_comm,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]

/-- `grp.homs.first-isomorphism#carry-back`: the cosets of the kernel `K` (here only a set) correspond
one to one to the values of `f`, with `aK` going to `f a`; and the coset whose value is the product
of the values of `aK` and `bK` is `abK`. -/
theorem carry_back {G H : Type*} [Group G] [Group H] (f : G →* H) :
    ∃ e : G ⧸ f.ker ≃ f.range, (∀ a : G, (e (QuotientGroup.mk a) : H) = f a) ∧
      ∀ a b : G, e.symm (e (QuotientGroup.mk a) * e (QuotientGroup.mk b)) =
        QuotientGroup.mk (a * b) := by
  refine ⟨(QuotientGroup.quotientKerEquivRange f).toEquiv, fun _ => rfl, fun a b => ?_⟩
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext (map_mul f a b).symm

/-- `grp.homs.first-isomorphism#smaller`: for `N` normal in `G` and contained in the kernel of `f`,
exactly one homomorphism on `G/N` sends each `aN` to `f a`. It has the same values as `f`, its kernel
is the image of the kernel of `f` in `G/N`, and it is injective exactly when `N` is the kernel. -/
theorem smaller {G H : Type*} [Group G] [Group H] (f : G →* H) (N : Subgroup G) [N.Normal]
    (hN : N ≤ f.ker) :
    (∃! g : G ⧸ N →* H, ∀ a : G, g (QuotientGroup.mk a) = f a) ∧
    ∀ g : G ⧸ N →* H, (∀ a : G, g (QuotientGroup.mk a) = f a) →
      g.range = f.range ∧ g.ker = f.ker.map (QuotientGroup.mk' N) ∧
      (Function.Injective g ↔ N = f.ker) := by
  refine ⟨⟨QuotientGroup.lift N f hN, fun _ => rfl, fun g hg => ?_⟩, fun g hg => ?_⟩
  · ext a
    exact hg a
  · have hk : g.ker = f.ker.map (QuotientGroup.mk' N) := by
      ext x
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      rw [MonoidHom.mem_ker, hg]
      constructor
      · exact fun h => ⟨a, h, rfl⟩
      · rintro ⟨b, hb, hba⟩
        rw [← hg, ← hba]
        exact (hg b).trans hb
    refine ⟨?_, hk, ?_⟩
    · ext y
      constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
        exact ⟨a, (hg a).symm⟩
      · rintro ⟨a, rfl⟩
        exact ⟨_, hg a⟩
    · rw [← MonoidHom.ker_eq_bot_iff, hk, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
      exact ⟨fun h => le_antisymm hN h, fun h => h.ge⟩

/-- A subgroup of `ℤ` other than `{0}` is isomorphic to `ℤ`. -/
theorem equiv_int (S : AddSubgroup ℤ) (hS : S ≠ ⊥) : Nonempty (ℤ ≃+ S) := by
  obtain ⟨a, h0⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hS
  have : Infinite S := Infinite.of_injective (fun n : ℤ => n • a) fun x y h =>
    mul_right_cancel₀ (Subtype.coe_ne_coe.2 h0) (by simpa using congrArg Subtype.val h)
  exact ⟨intCyclicAddEquiv⟩

/-- `grp.homs.first-isomorphism#neighbours`: the homomorphism from `ℤ` to `ℤ` that sends everything to
`0` has the kernel `ℤ`; the quotient by it has one element, and is not isomorphic to `ℤ`. Doubling on
`ℤ/4` has two elements in the kernel and two values, and `ℤ/4` is not isomorphic to a product of two
groups with two elements. In `ℤ` any two subgroups except `{0}` are isomorphic, and for each `n ≥ 1`
there is a quotient (by such a subgroup) with `n` elements. -/
theorem neighbours :
    (∃ f : ℤ →+ ℤ, (∀ x, f x = 0) ∧ f.ker = ⊤ ∧ Nat.card (ℤ ⧸ f.ker) = 1 ∧
      IsEmpty (ℤ ⧸ f.ker ≃+ ℤ)) ∧
    (∃ f : ZMod 4 →+ ZMod 4, (∀ x, f x = 2 * x) ∧ Nat.card f.ker = 2 ∧ Nat.card f.range = 2) ∧
    (∀ (A B : Type*) [AddGroup A] [AddGroup B], Nat.card A = 2 → Nat.card B = 2 →
      IsEmpty (ZMod 4 ≃+ A × B)) ∧
    (∀ S T : AddSubgroup ℤ, S ≠ ⊥ → T ≠ ⊥ → Nonempty (S ≃+ T)) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ S : AddSubgroup ℤ, S ≠ ⊥ ∧ Nat.card (ℤ ⧸ S) = n) := by
  refine ⟨⟨0, fun _ => rfl, AddMonoidHom.ker_zero, ?_, ⟨fun e => ?_⟩⟩,
    ⟨AddMonoidHom.mulLeft 2, fun _ => rfl, ?_, ?_⟩, fun A B _ _ hA hB => ⟨fun e => ?_⟩,
    fun S T hS hT => ?_, fun n hn => ⟨AddSubgroup.zmultiples (n : ℤ), ?_, ?_⟩⟩
  · rw [AddMonoidHom.ker_zero]
    simp
  · have : Subsingleton (ℤ ⧸ (0 : ℤ →+ ℤ).ker) := by
      rw [AddMonoidHom.ker_zero]
      exact QuotientAddGroup.subsingleton_quotient_top
    exact not_subsingleton ℤ e.symm.injective.subsingleton
  · have : ((AddMonoidHom.mulLeft (2 : ZMod 4)).ker : Set (ZMod 4)) = ({0, 2} : Finset (ZMod 4)) := by
      ext x
      revert x
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.coe_mulLeft]
      decide
    rw [← SetLike.coe_sort_coe, this, Nat.card_eq_card_toFinset, Finset.toFinset_coe]
    rfl
  · have : ((AddMonoidHom.mulLeft (2 : ZMod 4)).range : Set (ZMod 4)) =
        ({0, 2} : Finset (ZMod 4)) := by
      ext x
      revert x
      simp only [SetLike.mem_coe, AddMonoidHom.mem_range, AddMonoidHom.coe_mulLeft]
      decide
    rw [← SetLike.coe_sort_coe, this, Nat.card_eq_card_toFinset, Finset.toFinset_coe]
    rfl
  · have h : 2 • e 1 = 0 := by
      refine Prod.ext ?_ ?_
      · have := card_nsmul_eq_zero' (x := (e 1).1)
        rwa [hA] at this
      · have := card_nsmul_eq_zero' (x := (e 1).2)
        rwa [hB] at this
    rw [← map_nsmul, map_eq_zero_iff e e.injective] at h
    exact absurd h (by decide)
  · obtain ⟨e⟩ := equiv_int S hS
    obtain ⟨e'⟩ := equiv_int T hT
    exact ⟨e.symm.trans e'⟩
  · rw [Ne, AddSubgroup.zmultiples_eq_bot]
    omega
  · rw [Nat.card_congr (Int.quotientZMultiplesNatEquivZMod n).toEquiv, Nat.card_zmod]

/-- `grp.homs.first-isomorphism#second-third`: for `N` normal in `G` and a subgroup `H`, the
homomorphism `h ↦ hN` on `H` has the kernel `H ∩ N` and the values `HN/N`, the cosets of the elements
of `HN`. For normal subgroups `N ⊆ M`, `aN ↦ aM` is well defined, and is a homomorphism with kernel
`M/N` and with all of `G/M` as values. -/
theorem second_third {G : Type*} [Group G] :
    (∀ (N H : Subgroup G) [N.Normal], ∃ f : H →* G ⧸ N, (∀ h : H, f h = QuotientGroup.mk (h : G)) ∧
      f.ker.map H.subtype = H ⊓ N ∧
      ((H ⊔ N : Subgroup G) : Set G) = (H : Set G) * (N : Set G) ∧
      f.range = (H ⊔ N).map (QuotientGroup.mk' N)) ∧
    (∀ (N M : Subgroup G) [N.Normal] [M.Normal], N ≤ M →
      (∀ a b : G, (QuotientGroup.mk a : G ⧸ N) = QuotientGroup.mk b →
        (QuotientGroup.mk a : G ⧸ M) = QuotientGroup.mk b) ∧
      ∃ g : G ⧸ N →* G ⧸ M, (∀ a : G, g (QuotientGroup.mk a) = QuotientGroup.mk a) ∧
        g.ker = M.map (QuotientGroup.mk' N) ∧ g.range = ⊤) := by
  refine ⟨fun N H _ => ⟨(QuotientGroup.mk' N).comp H.subtype, fun _ => rfl, ?_,
    Subgroup.mul_normal H N, ?_⟩, fun N M _ _ hNM => ⟨fun a b h => ?_, ?_⟩⟩
  · rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk', Subgroup.map_comap_eq, Subgroup.range_subtype]
  · rw [MonoidHom.range_comp, Subgroup.range_subtype, Subgroup.map_sup,
      (Subgroup.map_eq_bot_iff N).2 (QuotientGroup.ker_mk' N).ge, sup_bot_eq]
  · rw [QuotientGroup.eq] at h ⊢
    exact hNM h
  · have hN : N ≤ (QuotientGroup.mk' M).ker := by rwa [QuotientGroup.ker_mk']
    obtain ⟨⟨g, hg, -⟩, h⟩ := smaller (QuotientGroup.mk' M) N hN
    obtain ⟨h1, h2, -⟩ := h g hg
    rw [QuotientGroup.ker_mk'] at h2
    exact ⟨g, hg, h2, h1.trans (QuotientGroup.range_mk' M)⟩

/-- `grp.homs.first-isomorphism#two-swaps`: `(a, b, c) ↦ 6a + 10b + 15c` is a homomorphism from `ℤ³`
onto `ℤ`, its kernel is generated by `(5, -3, 0)` and `(5, 0, -2)`, and `ℤ³` modulo the subgroup
generated by these two is isomorphic to `ℤ`. -/
theorem two_swaps :
    (∃ f : ℤ × ℤ × ℤ →+ ℤ, (∀ a b c, f (a, b, c) = 6 * a + 10 * b + 15 * c) ∧
      Function.Surjective f ∧ f.ker = AddSubgroup.closure {(5, -3, 0), (5, 0, -2)}) ∧
    Nonempty ((ℤ × ℤ × ℤ) ⧸ AddSubgroup.closure {((5, -3, 0) : ℤ × ℤ × ℤ), (5, 0, -2)} ≃+ ℤ) := by
  let f : ℤ × ℤ × ℤ →+ ℤ := AddMonoidHom.mk' (fun p => 6 * p.1 + 10 * p.2.1 + 15 * p.2.2)
    (fun p q => by simp only [Prod.fst_add, Prod.snd_add]; ring)
  have hf : ∀ a b c, f (a, b, c) = 6 * a + 10 * b + 15 * c := fun _ _ _ => rfl
  have hs : Function.Surjective f := fun x => ⟨(x, x, -x), by rw [hf]; ring⟩
  have hk : f.ker = AddSubgroup.closure {(5, -3, 0), (5, 0, -2)} := by
    ext ⟨a, b, c⟩
    rw [AddMonoidHom.mem_ker, hf, AddSubgroup.mem_closure_pair]
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul]
    constructor
    · intro h
      exact ⟨-(b / 3), -(c / 2), by omega, by omega, by omega⟩
    · rintro ⟨l, m, h1, h2, h3⟩
      omega
  refine ⟨⟨f, hf, hs, hk⟩, ⟨(QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hs)⟩⟩

/-- `grp.homs.first-isomorphism#a-quotient-like-itself`: `{1, -1}` is a subgroup of the nonzero complex
numbers with two elements, and the quotient by it is isomorphic to the nonzero complex numbers. For a
finite group `G` and a normal subgroup `N` with more than one element, `G/N` is not isomorphic to
`G`. -/
theorem a_quotient_like_itself :
    (∃ N : Subgroup ℂˣ, (N : Set ℂˣ) = {1, -1} ∧ Nat.card N = 2 ∧ Nonempty (ℂˣ ⧸ N ≃* ℂˣ)) ∧
    (∀ (G : Type*) [Group G] [Finite G] (N : Subgroup G) [N.Normal], 1 < Nat.card N →
      IsEmpty (G ⧸ N ≃* G)) := by
  have hs : Function.Surjective (powMonoidHom 2 : ℂˣ →* ℂˣ) := by
    intro z
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) two_pos
    have h0 : w ≠ 0 := by
      rintro rfl
      exact z.ne_zero (by rw [← hw]; simp)
    exact ⟨Units.mk0 w h0, Units.ext hw⟩
  have hN : ((powMonoidHom 2 : ℂˣ →* ℂˣ).ker : Set ℂˣ) = {1, -1} := by
    ext z
    rw [SetLike.mem_coe, MonoidHom.mem_ker, powMonoidHom_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff, Units.ext_iff, Units.ext_iff, Units.ext_iff]
    simp
  refine ⟨⟨(powMonoidHom 2 : ℂˣ →* ℂˣ).ker, hN, ?_,
    ⟨QuotientGroup.quotientKerEquivOfSurjective _ hs⟩⟩, fun G _ _ N _ h => ⟨fun e => ?_⟩⟩
  · rw [← SetLike.coe_sort_coe, hN, Nat.card_coe_set_eq, Set.ncard_pair]
    intro h
    have := congrArg Units.val h
    norm_num [Units.ext_iff] at this
  · have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup N
    rw [Nat.card_congr e.toEquiv] at h1
    have h2 : 0 < Nat.card G := Nat.card_pos
    nlinarith

end Arche.Drills.Claims.FirstIsomorphism
