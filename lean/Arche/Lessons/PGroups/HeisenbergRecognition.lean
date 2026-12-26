import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Recognising the Heisenberg group of order `p ^ 3` by a normal form
-/

namespace Arche.Lessons.PGroups.HeisenbergRecognition

open Subgroup
open scoped commutatorElement

/-! ## The model -/

/-- The entries `(a, b, c)` of the matrix `U(a, b, c)` with rows `1 a c`, `0 1 b`, `0 0 1`. -/
@[ext] structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

namespace Heis

variable {p : ℕ}

instance : Mul (Heis p) := ⟨fun u v => ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩⟩
instance : One (Heis p) := ⟨⟨0, 0, 0⟩⟩
instance : Inv (Heis p) := ⟨fun u => ⟨-u.a, -u.b, -u.c + u.a * u.b⟩⟩

theorem mul_def (u v : Heis p) :
    u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl

theorem inv_def (u : Heis p) : u⁻¹ = ⟨-u.a, -u.b, -u.c + u.a * u.b⟩ := rfl

theorem one_def : (1 : Heis p) = ⟨0, 0, 0⟩ := rfl

/-- The group `H_p`, with the product that `toMatrix` shows to be that of the matrices. -/
instance : Group (Heis p) where
  mul_assoc u v w := by
    simp only [mul_def, Heis.mk.injEq]
    exact ⟨by ring, by ring, by ring⟩
  one_mul u := by simp [mul_def, one_def]
  mul_one u := by simp [mul_def, one_def]
  inv_mul_cancel u := by simp [mul_def, one_def, inv_def]

/-- `H_p` as a group of matrices. -/
def toMatrix : Heis p →* Matrix (Fin 3) (Fin 3) (ZMod p) where
  toFun u := !![1, u.a, u.c; 0, 1, u.b; 0, 0, 1]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [one_def]
  map_mul' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, mul_def] <;> ring

theorem toMatrix_injective : Function.Injective (toMatrix (p := p)) := fun _ _ h =>
  Heis.ext (congrArg (fun M => M 0 1) h) (congrArg (fun M => M 1 2) h)
    (congrArg (fun M => M 0 2) h)

/-- `X = U(1, 0, 0)`. -/
def X (p : ℕ) : Heis p := ⟨1, 0, 0⟩
/-- `Y = U(0, 1, 0)`. -/
def Y (p : ℕ) : Heis p := ⟨0, 1, 0⟩
/-- `Z = U(0, 0, 1)`. -/
def Z (p : ℕ) : Heis p := ⟨0, 0, 1⟩

theorem commutator_XY : ⁅X p, Y p⁆ = Z p := by
  rw [commutatorElement_def]
  ext <;> simp [X, Y, Z, mul_def, inv_def]

theorem card_heis (p : ℕ) : Nat.card (Heis p) = p ^ 3 := by
  let e : Heis p ≃ ZMod p × ZMod p × ZMod p :=
    ⟨fun u => (u.a, u.b, u.c), fun t => ⟨t.1, t.2.1, t.2.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_zmod]; ring

theorem X_pow (n : ℕ) : X p ^ n = ⟨n, 0, 0⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [X, mul_def]

theorem Y_pow (n : ℕ) : Y p ^ n = ⟨0, n, 0⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [Y, mul_def]

theorem Z_pow (n : ℕ) : Z p ^ n = ⟨0, 0, n⟩ := by
  induction n with
  | zero => simp [one_def]
  | succ n ih => rw [pow_succ, ih]; ext <;> simp [Z, mul_def]

end Heis

/-! ## The normal form -/

/-- The hypotheses of the theorem. -/
structure Hyp (p : ℕ) {G : Type*} [Group G] (x y : G) : Prop where
  card : Nat.card G = p ^ 3
  ne : ⁅x, y⁆ ≠ 1
  comm_x : Commute ⁅x, y⁆ x
  comm_y : Commute ⁅x, y⁆ y
  x_pow : x ^ p = 1
  y_pow : y ^ p = 1
  z_pow : ⁅x, y⁆ ^ p = 1

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] {x y : G}

omit hp in
/-- Exponents are read modulo `p`. -/
theorem zpow_congr {g : G} (h : g ^ p = 1) {a b : ℤ} (e : a ≡ b [ZMOD p]) : g ^ a = g ^ b :=
  zpow_eq_zpow_iff_modEq.2 (e.of_dvd (by exact_mod_cast orderOf_dvd_of_pow_eq_one h))

namespace Hyp

variable (h : Hyp p x y)
include h

theorem finite : Finite G :=
  Nat.finite_of_card_ne_zero (by rw [h.card]; exact pow_ne_zero 3 hp.out.ne_zero)

/-- `x` and `y` generate `G`: a proper subgroup has order `1`, `p` or `p ^ 2` and is abelian. -/
theorem generate : closure {x, y} = ⊤ := by
  have := h.finite
  let K := closure {x, y}
  have hx : x ∈ K := subset_closure (by simp)
  have hy : y ∈ K := subset_closure (by simp)
  obtain ⟨k, hk, e⟩ := (Nat.dvd_prime_pow hp.out).1 (h.card ▸ K.card_subgroup_dvd_card)
  have nab : ¬ ∀ a b : K, a * b = b * a := fun ab =>
    h.ne (commutatorElement_eq_one_iff_mul_comm.2 (congrArg Subtype.val (ab ⟨x, hx⟩ ⟨y, hy⟩)))
  have k3 : k = 3 := by
    by_contra ne
    apply nab
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · have : Subsingleton K := (Nat.card_eq_one_iff_unique.1 (by simpa using e)).1
      exact fun a b => Subsingleton.elim _ _
    · have : IsCyclic K := isCyclic_of_prime_card (by simpa using e)
      exact fun a b => (IsCyclic.commGroup (α := K)).mul_comm a b
    · exact fun a b => (IsPGroup.commGroupOfCardEqPrimeSq (p := p) e).mul_comm a b
  exact eq_top_of_card_eq _ (by rw [h.card, ← k3]; exact e)

theorem central (g : G) : Commute ⁅x, y⁆ g := by
  have le : closure {x, y} ≤ centralizer {⁅x, y⁆} := by
    rw [closure_le]
    rintro _ (rfl | rfl)
    · exact mem_centralizer_singleton_iff.2 h.comm_x.symm.eq
    · exact mem_centralizer_singleton_iff.2 h.comm_y.symm.eq
  exact (mem_centralizer_singleton_iff.1 (le (h.generate ▸ mem_top g))).symm

/-- Moving `y` past `x`: `y^b x^a = z^(-ab) x^a y^b`. -/
theorem move (a b : ℤ) : y ^ b * x ^ a = ⁅x, y⁆ ^ (-(a * b)) * (x ^ a * y ^ b) := by
  have cy := h.central y
  have cx := h.central x
  -- `y x = z⁻¹ x y`, then `y x^a = z^(-a) x^a y`
  have h1 : SemiconjBy y x (⁅x, y⁆⁻¹ * x) := by
    change y * x = ⁅x, y⁆⁻¹ * x * y
    rw [commutatorElement_def]; group
  have h2 : y * x ^ a = ⁅x, y⁆ ^ (-a) * x ^ a * y := by
    have := (h1.zpow_right a).eq
    rwa [cx.inv_left.mul_zpow, inv_zpow, ← zpow_neg] at this
  -- the same for the powers of `y`
  have h3 : SemiconjBy (x ^ a) y (⁅x, y⁆ ^ a * y) := by
    change x ^ a * y = ⁅x, y⁆ ^ a * y * x ^ a
    rw [mul_assoc, h2, ← mul_assoc, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have h4 := (h3.zpow_right b).eq
  rw [(cy.zpow_left a).mul_zpow, ← zpow_mul] at h4
  rw [h4, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul]

/-- The product rule. -/
theorem mul_rule (a b c a' b' c' : ℤ) :
    x ^ a * y ^ b * ⁅x, y⁆ ^ c * (x ^ a' * y ^ b' * ⁅x, y⁆ ^ c') =
      x ^ (a + a') * y ^ (b + b') * ⁅x, y⁆ ^ (c + c' - a' * b) := by
  have cz (k : ℤ) (g : G) : g * ⁅x, y⁆ ^ k = ⁅x, y⁆ ^ k * g := ((h.central g).zpow_left k).eq.symm
  calc _ = x ^ a * y ^ b * (⁅x, y⁆ ^ c * (x ^ a' * y ^ b')) * ⁅x, y⁆ ^ c' := by
        simp only [mul_assoc]
    _ = x ^ a * (y ^ b * x ^ a') * y ^ b' * (⁅x, y⁆ ^ c * ⁅x, y⁆ ^ c') := by
        rw [← cz]; simp only [mul_assoc]
    _ = x ^ a * (x ^ a' * y ^ b * ⁅x, y⁆ ^ (-(a' * b))) * y ^ b' * (⁅x, y⁆ ^ c * ⁅x, y⁆ ^ c') := by
        rw [h.move, cz _ (x ^ a' * y ^ b)]
    _ = x ^ (a + a') * y ^ (b + b') * (⁅x, y⁆ ^ (-(a' * b)) * (⁅x, y⁆ ^ c * ⁅x, y⁆ ^ c')) := by
        rw [zpow_add, zpow_add]
        simp only [mul_assoc]
        rw [← mul_assoc (⁅x, y⁆ ^ (-(a' * b))) (y ^ b'), ← cz _ (y ^ b')]
        simp only [mul_assoc]
    _ = _ := by rw [← zpow_add, ← zpow_add]; congr 2; ring

/-- The normal form with exponents in `[0, p)`. -/
def form (_ : Hyp p x y) (t : Fin p × Fin p × Fin p) : G :=
  x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * ⁅x, y⁆ ^ (t.2.2 : ℕ)

/-- The residue of an integer in `[0, p)`. -/
def red (p : ℕ) [hp : Fact p.Prime] (a : ℤ) : Fin p :=
  ⟨(a % p).toNat, by
    have pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    have := Int.emod_lt_of_pos a pos
    have := Int.emod_nonneg a pos.ne'
    omega⟩

omit h in
theorem pow_red {g : G} (hg : g ^ p = 1) (a : ℤ) : g ^ (red p a : ℕ) = g ^ a := by
  rw [← zpow_natCast]
  apply zpow_congr hg
  have pos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have : ((red p a : ℕ) : ℤ) = a % p := Int.toNat_of_nonneg (Int.emod_nonneg a pos.ne')
  rw [this]
  exact Int.mod_modEq _ _

theorem reduce (a b c : ℤ) :
    x ^ a * y ^ b * ⁅x, y⁆ ^ c = h.form (red p a, red p b, red p c) := by
  rw [form, pow_red h.x_pow, pow_red h.y_pow, pow_red h.z_pow]

/-- The set of normal forms is closed under products, so it is a subgroup, and it is `G`. -/
theorem exists_form (g : G) : ∃ t, h.form t = g := by
  have := h.finite
  let S : Submonoid G :=
    { carrier := Set.range h.form
      one_mem' := ⟨_, by rw [← h.reduce 0 0 0]; simp⟩
      mul_mem' := by
        rintro _ _ ⟨t, rfl⟩ ⟨u, rfl⟩
        refine ⟨_, ((h.mul_rule t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2).trans (h.reduce _ _ _)).symm.trans ?_⟩
        simp only [zpow_natCast, form] }
  let K : Subgroup G := { S with
    inv_mem' := fun {g} hg => by
      rw [inv_eq_of_mul_eq_one_right (b := g ^ (orderOf g - 1))
        (by rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), pow_orderOf_eq_one])]
      exact S.pow_mem hg _ }
  have top : (⊤ : Subgroup G) ≤ K := by
    rw [← h.generate, closure_le]
    rintro _ (rfl | rfl)
    · exact ⟨_, by rw [← h.reduce 1 0 0]; simp⟩
    · exact ⟨_, by rw [← h.reduce 0 1 0]; simp⟩
  exact top (mem_top g)

/-- `p ^ 3` triples for `p ^ 3` elements. -/
theorem form_bijective : Function.Bijective h.form := by
  have := h.finite
  refine (Nat.bijective_iff_surjective_and_card _).2 ⟨h.exists_form, ?_⟩
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, h.card]; ring

/-- Two groups that satisfy the hypotheses are isomorphic, by the normal form. -/
theorem exists_iso {M : Type*} [Group M] {x' y' : M} (h' : Hyp p x' y') :
    ∃ e : G ≃* M, ∀ a b c : ℤ,
      e (x ^ a * y ^ b * ⁅x, y⁆ ^ c) = x' ^ a * y' ^ b * ⁅x', y'⁆ ^ c := by
  let e : G ≃ M := (Equiv.ofBijective _ h.form_bijective).symm.trans
    (Equiv.ofBijective _ h'.form_bijective)
  have he (a b c : ℤ) : e (x ^ a * y ^ b * ⁅x, y⁆ ^ c) = x' ^ a * y' ^ b * ⁅x', y'⁆ ^ c := by
    rw [h.reduce, h'.reduce]
    exact congrArg (Equiv.ofBijective _ h'.form_bijective)
      ((Equiv.ofBijective _ h.form_bijective).symm_apply_apply _)
  have ex (g : G) : ∃ a b c : ℤ, x ^ a * y ^ b * ⁅x, y⁆ ^ c = g := by
    obtain ⟨t, rfl⟩ := h.exists_form g
    exact ⟨t.1, t.2.1, t.2.2, by simp only [zpow_natCast, form]⟩
  refine ⟨{ e with map_mul' := fun g k => ?_ }, he⟩
  obtain ⟨a, b, c, rfl⟩ := ex g
  obtain ⟨a', b', c', rfl⟩ := ex k
  change e _ = e _ * e _
  rw [h.mul_rule, he, he, he, h'.mul_rule]

end Hyp

/-- `X` and `Y` satisfy the hypotheses. -/
theorem heis_hyp (p : ℕ) [hp : Fact p.Prime] : Hyp p (Heis.X p) (Heis.Y p) where
  card := Heis.card_heis p
  ne := by
    rw [Heis.commutator_XY]
    exact fun h => one_ne_zero (congrArg Heis.c h)
  comm_x := by rw [Heis.commutator_XY]; ext <;> simp [Heis.X, Heis.Z, Heis.mul_def]
  comm_y := by rw [Heis.commutator_XY]; ext <;> simp [Heis.Y, Heis.Z, Heis.mul_def]
  x_pow := by rw [Heis.X_pow, ZMod.natCast_self]; rfl
  y_pow := by rw [Heis.Y_pow, ZMod.natCast_self]; rfl
  z_pow := by rw [Heis.commutator_XY, Heis.Z_pow, ZMod.natCast_self]; rfl

/-- Certificate for `grp.pgroups.heisenberg-recognition.proof-normal-form`. -/
theorem normal_form (card : Nat.card G = p ^ 3) {z : G} (hz : z = ⁅x, y⁆) (ne : z ≠ 1)
    (cx : z * x = x * z) (cy : z * y = y * z) (xp : x ^ p = 1) (yp : y ^ p = 1) (zp : z ^ p = 1) :
    (∀ g : G, ∃! t : ℕ × ℕ × ℕ, (t.1 < p ∧ t.2.1 < p ∧ t.2.2 < p) ∧
      g = x ^ t.1 * y ^ t.2.1 * z ^ t.2.2) ∧
    (∀ a b c a' b' c' : ℤ, x ^ a * y ^ b * z ^ c * (x ^ a' * y ^ b' * z ^ c') =
      x ^ (a + a') * y ^ (b + b') * z ^ (c + c' - a' * b)) ∧
    (∀ a b : ℤ, a ≡ b [ZMOD p] → x ^ a = x ^ b ∧ y ^ a = y ^ b ∧ z ^ a = z ^ b) ∧
    ∃ e : G ≃* Heis p, e x = Heis.X p ∧ e y = Heis.Y p := by
  subst hz
  have h : Hyp p x y := ⟨card, ne, cx, cy, xp, yp, zp⟩
  refine ⟨fun g => ?_, h.mul_rule,
    fun a b e => ⟨zpow_congr xp e, zpow_congr yp e, zpow_congr zp e⟩, ?_⟩
  · obtain ⟨⟨a, b, c⟩, e⟩ := h.form_bijective.2 g
    refine ⟨(a, b, c), ⟨⟨a.2, b.2, c.2⟩, e.symm⟩, ?_⟩
    rintro ⟨a', b', c'⟩ ⟨⟨ha, hb, hc⟩, e'⟩
    have := h.form_bijective.1 (a₁ := (⟨a', ha⟩, ⟨b', hb⟩, ⟨c', hc⟩)) (a₂ := (a, b, c))
      (e'.symm.trans e.symm)
    exact congrArg (fun t : Fin p × Fin p × Fin p => ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ))) this
  · obtain ⟨e, he⟩ := h.exists_iso (heis_hyp p)
    exact ⟨e, by simpa using he 1 0 0, by simpa using he 0 1 0⟩

end Arche.Lessons.PGroups.HeisenbergRecognition
