import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.RingTheory.RootsOfUnity.Complex
import Arche.Lessons.Next.N4Sheets.Polynomials
import Arche.Lessons.Coverings.UniqueLift
import Arche.Lessons.Coverings.Deck

set_option autoImplicit false

/-! `top.sheets.cubic`: with `z = u + 1/u` the cubic `z³ - 3z` becomes `u³ + 1/u³`, and over the
three roots lies a covering with six sheets, whose symmetries permute the roots in all ways. -/

noncomputable section
namespace Arche.Lessons.Next.N4Sheets.Cubic
open Set Topology SharedA
open Arche.Lessons.Coverings

/-- `ω = e^{2πi/3}`. -/
def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
def f (z : ℂ) : ℂ := z ^ 3 - 3 * z
def r (u : ℂ) : ℂ := u + 1 / u
def g (u : ℂ) : ℂ := u ^ 3 + 1 / u ^ 3
abbrev B : Set ℂ := {2, -2}ᶜ
abbrev E : Set ℂ := {1, -1, 2, -2}ᶜ
/-- The space `Ê`. -/
abbrev Ehat : Set ℂ := {u | u ≠ 0 ∧ u ^ 6 ≠ 1}

lemma prim : IsPrimitiveRoot ω 3 := by
  simpa [ω] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
lemma ω3 : ω ^ 3 = 1 := prim.pow_eq_one

/-- `ω^k`, with the exponent modulo `3`. -/
def w (k : ZMod 3) : ℂ := ω ^ k.val
@[simp] lemma w_zero : w 0 = 1 := by simp [w]
lemma w_add (i j : ZMod 3) : w (i + j) = w i * w j := by
  rw [w, w, w, ← pow_add, ZMod.val_add, ← pow_eq_pow_mod _ ω3]
lemma w_ne (i : ZMod 3) : w i ≠ 0 := pow_ne_zero _ (prim.ne_zero (by norm_num))
lemma w_sub (i j : ZMod 3) : w (i - j) = w i / w j := by
  rw [eq_div_iff (w_ne j), ← w_add, sub_add_cancel]
lemma w_cube (i : ZMod 3) : w i ^ 3 = 1 := by
  rw [w, ← pow_mul, mul_comm, pow_mul, ω3, one_pow]
lemma w_inj {i j : ZMod 3} (h : w i = w j) : i = j :=
  ZMod.val_injective 3 (prim.pow_inj (ZMod.val_lt i) (ZMod.val_lt j) h)
/-- All cube roots of a number are found from one of them. -/
lemma cube_roots {u v : ℂ} (hu : u ≠ 0) (h : v ^ 3 = u ^ 3) : ∃ k, v = w k * u := by
  obtain ⟨i, hi, e⟩ := prim.eq_pow_of_pow_eq_one (ξ := v / u)
    (by rw [div_pow, h, div_self (pow_ne_zero 3 hu)])
  refine ⟨(i : ZMod 3), ?_⟩
  rw [w, ZMod.val_cast_of_lt hi, e, div_mul_cancel₀ _ hu]

/-! ### Step 1 -/

/-- `f ∘ r = g`. -/
lemma f_r {u : ℂ} (hu : u ≠ 0) : f (r u) = g u := by
  unfold f r g; field_simp; ring

lemma r_eq {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : r u = r v ↔ u = v ∨ u = 1 / v := by
  have : r u - r v = (u - v) * (1 - 1 / (u * v)) := by unfold r; field_simp; ring
  rw [← sub_eq_zero, this, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_div_iff hv,
    eq_div_iff (mul_ne_zero hu hv), one_mul]

lemma turned {u : ℂ} (hu : u ∈ Ehat) (k : ZMod 3) : w k * u ∈ Ehat := by
  refine ⟨mul_ne_zero (w_ne k) hu.1, ?_⟩
  rw [mul_pow, show w k ^ 6 = (w k ^ 3) ^ 2 by ring, w_cube, one_pow, one_mul]; exact hu.2
lemma inverted {u : ℂ} (hu : u ∈ Ehat) : u⁻¹ ∈ Ehat :=
  ⟨inv_ne_zero hu.1, by rw [inv_pow, ne_eq, inv_eq_one]; exact hu.2⟩
lemma g_turn (k : ZMod 3) (u : ℂ) : g (w k * u) = g u := by
  unfold g; rw [mul_pow, w_cube, one_mul]
lemma g_inv (u : ℂ) : g u⁻¹ = g u := by
  unfold g; rw [inv_pow, one_div, inv_inv, one_div, add_comm]

/-- For `u ∈ Ê` the three roots are different. -/
lemma roots_ne {u : ℂ} (hu : u ∈ Ehat) {j k : ZMod 3} (h : r (w k * u) = r (w j * u)) : k = j := by
  rcases (r_eq (turned hu k).1 (turned hu j).1).1 h with h | h
  · exact w_inj (mul_right_cancel₀ hu.1 h)
  · rw [eq_div_iff (turned hu j).1] at h
    refine absurd ?_ hu.2
    calc u ^ 6 = (w k ^ 3) * (w j ^ 3) * u ^ 6 := by rw [w_cube, w_cube]; ring
      _ = (w k * u * (w j * u)) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]

/-- The three different numbers are roots of the cubic, so they are all the roots. -/
lemma partB {u : ℂ} (hu : u ∈ Ehat) :
    {z | f z = g u} = range fun k : ZMod 3 => r (w k * u) := by
  have hr (k) : f (r (w k * u)) = g u := (f_r (turned hu k).1).trans (g_turn k u)
  have inj : Function.Injective fun k : ZMod 3 => r (w k * u) := fun _ _ h => roots_ne hu h
  have S1 : 1 ≤ Polynomials.cubic.natDegree := by rw [Polynomials.cubic_degree]; norm_num
  have e : {z | f z = g u} = Polynomials.cubic.eval ⁻¹' {g u} := by
    ext z; simp [f]
  symm
  refine eq_of_subset_of_ncard_le (by rintro _ ⟨k, rfl⟩; exact hr k) ?_
    (e ▸ Polynomials.fibre_finite S1 _)
  rw [e, ← image_univ, ncard_image_of_injective _ inj, ncard_univ, Nat.card_zmod]
  exact (Polynomials.fibre_le S1 _).trans Polynomials.cubic_degree.le

/-! ### Step 2 -/

/-- The equation `t + 1/t = c` has a solution. -/
lemma solve (c : ℂ) : ∃ t : ℂ, t ≠ 0 ∧ r t = c := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 - 4) (n := 2) (by norm_num)
  have e : (c + s) / 2 * ((c - s) / 2) = 1 := by linear_combination (-1 / 4) * hs
  have h0 : (c + s) / 2 ≠ 0 := left_ne_zero_of_mul_eq_one e
  exact ⟨(c + s) / 2, h0, by rw [r, ← eq_div_iff_mul_eq h0 |>.2 ((mul_comm _ _).trans e)]; ring⟩

lemma g_eq (u : ℂ) : g u = r (u ^ 3) := rfl

/-- `g(u) ∈ B` for `u ∈ Ê`. -/
lemma g_mem {u : ℂ} (h0 : u ≠ 0) : g u ∈ B ↔ u ^ 6 ≠ 1 := by
  have h3 : u ^ 3 ≠ 0 := pow_ne_zero 3 h0
  have e2 : g u - 2 = (u ^ 3 - 1) ^ 2 / u ^ 3 := by unfold g; field_simp; ring
  have e2' : g u + 2 = (u ^ 3 + 1) ^ 2 / u ^ 3 := by unfold g; field_simp; ring
  have : g u ∈ ({2, -2} : Set ℂ) ↔ u ^ 6 = 1 := by
    rw [mem_insert_iff, mem_singleton_iff, ← sub_eq_zero, e2, ← add_eq_zero_iff_eq_neg, e2',
      div_eq_zero_iff, div_eq_zero_iff, or_iff_left h3, or_iff_left h3, sq_eq_zero_iff,
      sq_eq_zero_iff, ← mul_eq_zero, ← sub_eq_zero (a := u ^ 6)]
    ring_nf
  exact not_congr this

lemma f_mem {z : ℂ} : f z ∈ B ↔ z ∈ E := by
  have := Set.ext_iff.1 Polynomials.cubic_preimage z
  rw [mem_preimage, Polynomials.cubic_eval] at this
  exact not_congr this

lemma r_mem {u : ℂ} (h0 : u ≠ 0) : r u ∈ E ↔ u ∈ Ehat := by
  rw [← f_mem, f_r h0, g_mem h0]; exact ⟨fun h => ⟨h0, h⟩, fun h => h.2⟩

def fE (z : E) : B := ⟨f z, f_mem.2 z.2⟩
def rE (u : Ehat) : E := ⟨r u, (r_mem u.2.1).2 u.2⟩
def gB (u : Ehat) : B := ⟨g u, (g_mem u.2.1).2 u.2.2⟩

lemma fE_rE : fE ∘ rE = gB := funext fun u => Subtype.ext (f_r u.2.1)

/-- The inverse function theorem. -/
lemma local_homeo {h h' : ℂ → ℂ} {A : Set ℂ} (H : ∀ u ∈ A, HasStrictDerivAt h (h' u) u)
    (n : ∀ u ∈ A, h' u ≠ 0) : IsLocalHomeomorphOn h A := by
  intro z hz
  have e := (H z hz).hasStrictFDerivAt_equiv (n z hz)
  exact ⟨e.toOpenPartialHomeomorph _, e.mem_toOpenPartialHomeomorph_source,
    e.toOpenPartialHomeomorph_coe.symm⟩

lemma exc_finite : ({u : ℂ | u = 0 ∨ u ^ 6 = 1}).Finite := by
  have : {u : ℂ | u = 0 ∨ u ^ 6 = 1} = {0} ∪ (Polynomial.nthRoots 6 (1 : ℂ)).toFinset := by
    ext u; simp [Polynomial.mem_nthRoots]
  rw [this]; exact Finset.finite_toSet _
lemma ehat_eq : Ehat = {u : ℂ | u = 0 ∨ u ^ 6 = 1}ᶜ := by ext; simp
lemma ehat_open : IsOpen Ehat := ehat_eq ▸ exc_finite.isClosed.isOpen_compl
lemma b_open : IsOpen B := (toFinite _).isClosed.isOpen_compl
lemma e_open : IsOpen E := (toFinite _).isClosed.isOpen_compl
instance : LocallyPathConnectedSpace B := b_open.locallyPathConnectedSpace
instance conn : PathConnectedSpace Ehat :=
  isPathConnected_iff_pathConnectedSpace.1 (ehat_eq ▸ Polynomials.plane exc_finite)

lemma r_deriv {u : ℂ} (h0 : u ≠ 0) : HasStrictDerivAt r ((u ^ 2 - 1) / u ^ 2) u := by
  have := (hasStrictDerivAt_id u).add (hasStrictDerivAt_inv h0)
  have e : r = id + Inv.inv := funext fun u => by simp [r]
  rw [e]
  convert this using 1
  field_simp
  ring

lemma g_deriv {u : ℂ} (h0 : u ≠ 0) : HasStrictDerivAt g (3 * (u ^ 6 - 1) / u ^ 4) u := by
  have := (r_deriv (pow_ne_zero 3 h0)).comp u (hasStrictDerivAt_pow 3 u)
  have e : 3 * (u ^ 6 - 1) / u ^ 4 = ((u ^ 3) ^ 2 - 1) / (u ^ 3) ^ 2 * ((3 : ℕ) * u ^ (3 - 1)) := by
    field_simp
    push_cast
    ring
  rw [e]
  exact this

lemma rE_local : IsLocalHomeomorph rE := by
  refine restrict_local ehat_open e_open (local_homeo (fun u hu => r_deriv hu.1) fun u hu => ?_) rE
    fun _ => rfl
  refine div_ne_zero (fun h => hu.2 ?_) (pow_ne_zero 2 hu.1)
  rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, sub_eq_zero.1 h, one_pow]
lemma gB_local : IsLocalHomeomorph gB := by
  refine restrict_local ehat_open b_open (local_homeo (fun u hu => g_deriv hu.1) fun u hu => ?_) gB
    fun _ => rfl
  exact div_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.2 hu.2)) (pow_ne_zero 4 hu.1)

lemma rE_surj : Function.Surjective rE := by
  intro z
  obtain ⟨u, h0, h⟩ := solve z
  exact ⟨⟨u, (r_mem h0).1 (h ▸ z.2)⟩, Subtype.ext h⟩

/-- Over each `z ∈ E` lie two points. -/
lemma rE_card (z : E) : (rE ⁻¹' {z}).ncard = 2 := by
  obtain ⟨u, rfl⟩ := rE_surj z
  refine ncard_eq_two.2 ⟨u, ⟨_, inverted u.2⟩, fun h => u.2.2 ?_, ?_⟩
  · have h : u.1 = u.1⁻¹ := congrArg Subtype.val h
    have : u.1 ^ 2 = 1 := by rw [sq]; nth_rw 2 [h]; exact mul_inv_cancel₀ u.2.1
    rw [show u.1 ^ 6 = (u.1 ^ 2) ^ 3 by ring, this, one_pow]
  · ext v
    refine Subtype.ext_iff.trans ((r_eq v.2.1 u.2.1).trans ?_)
    simp [Subtype.ext_iff]

/-! ### The six maps -/

/-- The group of the six maps, `r i ↦ (u ↦ ωⁱu)` and `sr i ↦ (u ↦ 1/(ωⁱu))`. -/
abbrev G := DihedralGroup 3

def act : G → Ehat → Ehat
  | .r i, u => ⟨w i * u, turned u.2 i⟩
  | .sr i, u => ⟨(w i * u)⁻¹, inverted (turned u.2 i)⟩

instance : MulAction G Ehat where
  smul := act
  one_smul u := Subtype.ext (by change w 0 * u.1 = u; simp)
  mul_smul a b u := by
    have hu := u.2.1
    rcases a with i | i <;> rcases b with j | j <;> apply Subtype.ext
    · change w (i + j) * u.1 = w i * (w j * u); rw [w_add]; ring
    · change (w (j - i) * u.1)⁻¹ = w i * (w j * u)⁻¹
      have := w_ne i; have := w_ne j; rw [w_sub]; field_simp
    · change (w (i + j) * u.1)⁻¹ = (w i * (w j * u))⁻¹; rw [w_add]; ring
    · change w (j - i) * u.1 = (w i * (w j * u)⁻¹)⁻¹
      have := w_ne i; have := w_ne j; rw [w_sub]; field_simp

lemma r_smul (i : ZMod 3) (u : Ehat) : ((DihedralGroup.r i : G) • u).1 = w i * u := rfl
lemma sr_smul (i : ZMod 3) (u : Ehat) : ((DihedralGroup.sr i : G) • u).1 = (w i * u)⁻¹ := rfl

instance : ContinuousConstSMul G Ehat where
  continuous_const_smul a := by
    rcases a with i | i <;> refine Continuous.subtype_mk (f := fun u : Ehat => _) ?_ _
    · exact continuous_const.mul continuous_subtypeVal
    · exact (continuous_const.mul continuous_subtypeVal).inv₀ fun u => (turned u.2 i).1

lemma gB_smul (a : G) (u : Ehat) : gB (a • u) = gB u := by
  rcases a with i | i <;> apply Subtype.ext
  · exact g_turn i u
  · exact (g_inv _).trans (g_turn i u)

/-- If `g(v) = g(u)`, one of the six maps takes `u` to `v`. -/
lemma gB_eq {u v : Ehat} : gB v = gB u ↔ ∃ a : G, a • u = v := by
  refine ⟨fun h => ?_, fun ⟨a, h⟩ => h ▸ gB_smul a u⟩
  rcases (r_eq (pow_ne_zero 3 v.2.1) (pow_ne_zero 3 u.2.1)).1 (congrArg Subtype.val h) with h | h
  · obtain ⟨k, h⟩ := cube_roots u.2.1 h
    exact ⟨.r k, Subtype.ext h.symm⟩
  · obtain ⟨k, h⟩ := cube_roots (u := v.1⁻¹) (v := u.1) (inv_ne_zero v.2.1)
      (by rw [inv_pow, h, one_div, inv_inv])
    refine ⟨.sr (-k), Subtype.ext ?_⟩
    rw [sr_smul, h, ← mul_assoc, ← w_add, neg_add_cancel, w_zero, one_mul, inv_inv]

/-- Only the identity has a fixed point. -/
lemma free (a : G) (u : Ehat) (h : a • u = u) : a = 1 := by
  have h := congrArg Subtype.val h
  rcases a with i | i
  · rw [r_smul] at h
    have : i = 0 := w_inj ((mul_eq_right₀ u.2.1).1 h |>.trans w_zero.symm)
    rw [this]; rfl
  · rw [sr_smul, inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv₀ u.2.1] at h
    refine absurd ?_ u.2.2
    calc u.1 ^ 6 = w i ^ 3 * u.1 ^ 6 := by rw [w_cube, one_mul]
      _ = (w i * u.1 * u.1) ^ 3 := by ring
      _ = 1 := by rw [h, one_pow]

lemma smul_inj {a b : G} {u : Ehat} (h : a • u = b • u) : a = b :=
  (inv_mul_eq_one.1 (free (b⁻¹ * a) u (by rw [mul_smul, h, inv_smul_smul]))).symm

/-- Take a solution of `t + 1/t = c`, and a cube root of it. -/
lemma gB_surj : Function.Surjective gB := by
  intro c
  obtain ⟨t, h0, h⟩ := solve c
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq t (n := 3) (by norm_num)
  have u0 : u ≠ 0 := by rintro rfl; exact h0 (by rw [← hu]; norm_num)
  have e : g u = c := by rw [g_eq, hu, h]
  exact ⟨⟨u, u0, (g_mem u0).1 (e ▸ c.2)⟩, Subtype.ext e⟩

/-- Over each point of `B` lie six points. -/
lemma gB_card (c : B) : (gB ⁻¹' {c}).ncard = 6 := by
  obtain ⟨u, rfl⟩ := gB_surj c
  have : gB ⁻¹' {gB u} = range fun a : G => a • u := by ext v; exact gB_eq
  rw [this, ← image_univ, ncard_image_of_injective _ fun _ _ h => smul_inj h, ncard_univ,
    DihedralGroup.nat_card]

lemma rE_covering : IsCoveringMap rE :=
  (FiniteFibres.finiteFibres rE_local.continuous rE_local).1 2 (by norm_num) rE_card
lemma gB_covering : IsCoveringMap gB :=
  (FiniteFibres.finiteFibres gB_local.continuous gB_local).1 6 (by norm_num) gB_card

/-! ### Step 3 -/

/-- The six maps as deck transformations. -/
def toDeck : G →* deck gB where
  toFun a := ⟨Homeomorph.smul a, funext (gB_smul a)⟩
  map_one' := Subtype.ext (Homeomorph.ext fun u => one_smul G u)
  map_mul' a b := Subtype.ext (Homeomorph.ext fun u => mul_smul a b u)

lemma toDeck_bij : Function.Bijective toDeck := by
  obtain ⟨u⟩ : Nonempty Ehat := inferInstance
  constructor
  · intro a b h
    exact smul_inj (u := u) (congrArg (fun φ : deck gB => φ.val u) h)
  · intro φ
    obtain ⟨a, ha⟩ := gB_eq.1 (congrFun φ.2 u)
    refine ⟨a, Subtype.ext (Homeomorph.ext (congrFun ?_))⟩
    exact UniqueLift.uniqueLift gB_covering (toDeck a).val.continuous φ.val.continuous
      ((toDeck a).2.trans φ.2.symm) u ha

def deckIso : G ≃* deck gB := MulEquiv.ofBijective toDeck toDeck_bij

/-- The permutation of the three functions that belongs to a map. -/
def perm : G →* Equiv.Perm (ZMod 3) where
  toFun
    | .r i => Equiv.subRight i
    | .sr i => Equiv.subLeft i
  map_one' := by decide
  map_mul' := by decide

lemma perm_spec (a : G) (k : ZMod 3) (u : Ehat) :
    r (w (perm a k) * (a • u).1) = r (w k * u) := by
  have hu := u.2.1
  have hk := w_ne k
  rcases a with i | i
  · change r (w (k - i) * (w i * u)) = _
    have := w_ne i; rw [w_sub]; congr 1; field_simp
  · change r (w (i - k) * (w i * u)⁻¹) = _
    have := w_ne i
    rw [w_sub]
    exact (r_eq (by positivity) (by positivity)).2 (.inr (by field_simp))

/-- A map that fixes all three functions is the identity. -/
lemma perm_inj : Function.Injective perm := by
  obtain ⟨u⟩ : Nonempty Ehat := inferInstance
  refine (injective_iff_map_eq_one perm).2 fun a ha => ?_
  have fix (k) : r (w k * (a • u).1) = r (w k * u) := by simpa [ha] using perm_spec a k u
  have h0 := fix 0
  rw [w_zero, one_mul, one_mul, r_eq (a • u).2.1 u.2.1] at h0
  rcases h0 with h | h
  · exact free a u (Subtype.ext h)
  · have h1 := fix 1
    -- `r(ω/u) = r(ω²u)`
    have h2 : r (w 1 * (a • u).1) = r (w (-1) * u) := by
      have hu := u.2.1
      have := w_ne 1
      rw [h, show (-1 : ZMod 3) = 0 - 1 by rfl, w_sub, w_zero]
      exact (r_eq (by positivity) (by positivity)).2 (.inr (by field_simp))
    exact absurd (roots_ne u.2 (h2.symm.trans h1)) (by decide)

lemma perm_bij : Function.Bijective perm := by
  refine (Nat.bijective_iff_injective_and_card _).2 ⟨perm_inj, ?_⟩
  rw [DihedralGroup.nat_card, Nat.card_perm, Nat.card_zmod]; rfl

/-- `top.sheets.cubic.proof`. -/
theorem cubic :
    -- (a)
    (IsCoveringMap rE ∧ (∀ z, (rE ⁻¹' {z}).ncard = 2) ∧ IsCoveringMap gB ∧
      (∀ c, (gB ⁻¹' {c}).ncard = 6) ∧ fE ∘ rE = gB ∧ IsPathConnected Ehat) ∧
    -- (b)
    (∀ u ∈ Ehat, {z : ℂ | z ^ 3 - 3 * z = g u} = {r u, r (ω * u), r (ω ^ 2 * u)} ∧
      r u ≠ r (ω * u) ∧ r u ≠ r (ω ^ 2 * u) ∧ r (ω * u) ≠ r (ω ^ 2 * u)) ∧
    -- (c)
    ((∀ φ : Ehat ≃ₜ Ehat, φ ∈ deck gB ↔
        ∃ k : Fin 3, (∀ u, (φ u : ℂ) = ω ^ k.val * u) ∨ ∀ u, (φ u : ℂ) = ω ^ k.val / u) ∧
      (∀ k : Fin 3, (∃ φ ∈ deck gB, ∀ u, (φ u : ℂ) = ω ^ k.val * u) ∧
        ∃ φ ∈ deck gB, ∀ u, (φ u : ℂ) = ω ^ k.val / u) ∧ Nat.card (deck gB) = 6 ∧
      (∀ u v, gB u = gB v → ∃ φ ∈ deck gB, φ u = v) ∧ (∀ u, (Deck.H gB_covering u).Normal) ∧
      ∃ Φ : deck gB ≃* Equiv.Perm (Fin 3), ∀ (φ : deck gB) (k : Fin 3) (u : Ehat),
        r (ω ^ (Φ φ k).val * φ.val u) = r (ω ^ k.val * u)) := by
  have trans (u v) (h : gB u = gB v) : ∃ φ ∈ deck gB, φ u = v := by
    obtain ⟨a, ha⟩ := gB_eq.1 h.symm
    exact ⟨_, (toDeck a).2, ha⟩
  have flip (k : ZMod 3) (u : ℂ) : (w (-k) * u)⁻¹ = w k / u := by
    have := w_ne k
    rw [← zero_sub, w_sub, w_zero, mul_inv, one_div, inv_inv, div_eq_mul_inv]
  refine ⟨⟨rE_covering, rE_card, gB_covering, gB_card, fE_rE,
    isPathConnected_iff_pathConnectedSpace.2 conn⟩, fun u hu => ?_, fun φ => ⟨fun h => ?_, ?_⟩,
    fun k => ⟨⟨_, (toDeck (.r k)).2, fun u => rfl⟩, _, (toDeck (.sr (-k))).2, fun u => flip k u⟩,
    ?_, trans, fun u => ?_, ?_⟩
  · have w1 : w 1 = ω := pow_one ω
    have w2 : w 2 = ω ^ 2 := rfl
    have ne {j k : ZMod 3} (h : k ≠ j) : r (w k * u) ≠ r (w j * u) := fun e => h (roots_ne hu e)
    refine ⟨(partB hu).trans ?_, ?_, ?_, ?_⟩
    · ext z
      rw [mem_range]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · exact .inl (by change r (w 0 * u) = _; rw [w_zero, one_mul])
        · exact .inr (.inl (by change r (w 1 * u) = _; rw [w1]))
        · exact .inr (.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp only [w1]⟩
        · exact ⟨2, by simp only [w2]⟩
    · simpa [w1] using ne (show (0 : ZMod 3) ≠ 1 by decide)
    · simpa [w2] using ne (show (0 : ZMod 3) ≠ 2 by decide)
    · simpa [w1, w2] using ne (show (1 : ZMod 3) ≠ 2 by decide)
  · obtain ⟨a, ha⟩ := toDeck_bij.2 ⟨φ, h⟩
    have ha (u) : a • u = φ u := congrArg (fun φ : deck gB => φ.val u) ha
    rcases a with i | i
    · exact ⟨i, .inl fun u => congrArg Subtype.val (ha u).symm⟩
    · refine ⟨(-i : ZMod 3), .inr fun u => (congrArg Subtype.val (ha u).symm).trans ?_⟩
      have := flip (-i) u
      rwa [neg_neg] at this
  · rintro ⟨k, h | h⟩
    · exact funext fun u => (congrArg gB (Subtype.ext (h u))).trans (gB_smul (.r k) u)
    · exact funext fun u => (congrArg gB (show φ u = (DihedralGroup.sr (-k) : G) • u from
        Subtype.ext ((h u).trans (flip k u).symm))).trans
        (gB_smul (.sr (-k)) u)
  · rw [← Nat.card_congr deckIso.toEquiv, DihedralGroup.nat_card]
  · refine (Deck.transitive gB_covering u).1 fun a b => ?_
    obtain ⟨φ, h, e⟩ := trans a b (a.2.trans b.2.symm)
    exact ⟨⟨φ, h⟩, Subtype.ext e⟩
  · refine ⟨deckIso.symm.trans (MulEquiv.ofBijective perm perm_bij), fun φ k u => ?_⟩
    obtain ⟨a, rfl⟩ := deckIso.surjective φ
    change r (w (perm (deckIso.symm (deckIso a)) k) * (a • u).1) = r (w k * u)
    rw [deckIso.symm_apply_apply]
    exact perm_spec a k u

end Arche.Lessons.Next.N4Sheets.Cubic
