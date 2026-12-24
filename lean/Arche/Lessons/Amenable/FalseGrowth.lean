import Arche.Lessons.Amenable.Solvable
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Arche.Lessons.Amenable.FalseGrowth

open Geometric.FreeNotAmenable (Amen loss)
open scoped Classical

noncomputable section

/-- A pair `(f, k)`: the lamps that are on, and the position of the lamplighter. -/
@[ext] structure Lamp where
  f : ℤ →₀ ZMod 2
  k : ℤ

/-- The function `f(· - k)`. -/
def move (k : ℤ) (f : ℤ →₀ ZMod 2) : ℤ →₀ ZMod 2 := f.equivMapDomain (Equiv.addRight k)

@[simp] lemma move_apply (k f i) : move k f i = f (i - k) := rfl

namespace Lamp

instance : One Lamp := ⟨⟨0, 0⟩⟩
instance : Mul Lamp := ⟨fun p q => ⟨p.f + move p.k q.f, p.k + q.k⟩⟩
instance : Inv Lamp := ⟨fun p => ⟨-move (-p.k) p.f, -p.k⟩⟩

@[simp] lemma one_f : (1 : Lamp).f = 0 := rfl
@[simp] lemma one_k : (1 : Lamp).k = 0 := rfl
@[simp] lemma mul_f (p q : Lamp) : (p * q).f = p.f + move p.k q.f := rfl
@[simp] lemma mul_k (p q : Lamp) : (p * q).k = p.k + q.k := rfl
@[simp] lemma inv_f (p : Lamp) : (p⁻¹).f = -move (-p.k) p.f := rfl
@[simp] lemma inv_k (p : Lamp) : (p⁻¹).k = -p.k := rfl

instance : Group Lamp where
  mul_assoc p q r := by
    ext i
    · simp [add_assoc, sub_sub]
    · simp [add_assoc]
  one_mul p := by ext i <;> simp
  mul_one p := by ext i <;> simp
  inv_mul_cancel p := by ext i <;> simp

end Lamp

/-- One step. -/
def t : Lamp := ⟨0, 1⟩
/-- Switching the lamp at the present position. -/
def s : Lamp := ⟨Finsupp.single 0 1, 0⟩

lemma t_pow (n : ℤ) : t ^ n = ⟨0, n⟩ := by
  have hp (n : ℕ) : t ^ n = ⟨0, n⟩ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, ih]; ext i <;> simp [t]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, hp]
  · rw [zpow_neg, zpow_natCast, hp]; ext i <;> simp

/-- Switching the lamp at the place `i`. -/
lemma switch (i : ℤ) : t ^ i * s * (t ^ i)⁻¹ = ⟨Finsupp.single i 1, 0⟩ := by
  rw [t_pow]
  ext j
  · simp [s, Finsupp.single_apply, sub_eq_zero, eq_comm]
  · simp [s]

/-- The two elements generate the group. -/
lemma generated : Subgroup.closure {s, t} = (⊤ : Subgroup Lamp) := by
  apply top_unique
  rintro ⟨f, k⟩ -
  set H := Subgroup.closure ({s, t} : Set Lamp)
  have hs : s ∈ H := Subgroup.subset_closure (by simp)
  have ht : t ∈ H := Subgroup.subset_closure (by simp)
  have lamps : ∀ f : ℤ →₀ ZMod 2, (⟨f, 0⟩ : Lamp) ∈ H := by
    intro f
    induction f using Finsupp.induction with
    | zero => exact one_mem H
    | single_add i a f _ ha ih =>
      have ha : a = 1 := by revert ha; revert a; decide
      subst ha
      have e : (⟨Finsupp.single i 1 + f, 0⟩ : Lamp) = ⟨Finsupp.single i 1, 0⟩ * ⟨f, 0⟩ := by
        ext j <;> simp
      rw [e, ← switch]
      exact mul_mem (mul_mem (mul_mem (H.zpow_mem ht i) hs) (inv_mem (H.zpow_mem ht i))) ih
  have e : (⟨f, k⟩ : Lamp) = ⟨f, 0⟩ * t ^ k := by rw [t_pow]; ext j <;> simp
  rw [e]
  exact mul_mem (lamps f) (H.zpow_mem ht k)

/-- The position, a homomorphism to the integers. -/
def pos : Lamp →* Multiplicative ℤ where
  toFun p := Multiplicative.ofAdd p.k
  map_one' := rfl
  map_mul' _ _ := rfl

lemma pos_onto : Function.Surjective pos := fun k => ⟨⟨0, k.toAdd⟩, rfl⟩

lemma ker_pos (p : Lamp) : p ∈ pos.ker ↔ p.k = 0 := by
  rw [MonoidHom.mem_ker]; exact Iff.rfl

/-- The elements with `k = 0` form an abelian subgroup. -/
lemma lamps_commute (a b : pos.ker) : a * b = b * a := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  rw [ker_pos] at ha hb
  apply Subtype.ext
  ext i
  · simp [ha, hb, add_comm]
  · simp [ha, hb]

/-- An abelian normal subgroup with an abelian quotient: the group is solvable. -/
lemma isSolvable : Group.IsSolvable Lamp := by
  have : Group.IsSolvable pos.ker := Group.isSolvable_of_comm lamps_commute
  exact Group.isSolvable_of_ker_le_range pos.ker.subtype pos (by rw [Subgroup.range_subtype])

/-! Growth. -/

/-- The set of the products of at most `n` elements of `S ∪ S⁻¹`. -/
def words {G : Type*} [Group G] (S : Finset G) (n : ℕ) : Set G :=
  {g | ∃ w : List G, w.length ≤ n ∧ (∀ x ∈ w, x ∈ S ∨ x⁻¹ ∈ S) ∧ w.prod = g}

/-- The growth function. -/
def growth {G : Type*} [Group G] (S : Finset G) (n : ℕ) : ℕ := (words S n).ncard

lemma words_mono {G : Type*} [Group G] (S : Finset G) {m n : ℕ} (h : m ≤ n) :
    words S m ⊆ words S n := fun _ ⟨w, hw, h'⟩ => ⟨w, hw.trans h, h'⟩

lemma words_finite {G : Type*} [Group G] (S : Finset G) (n : ℕ) : (words S n).Finite := by
  let T := S ∪ S.image (·⁻¹)
  refine ((List.finite_length_le T n).image fun w => (w.map Subtype.val).prod).subset ?_
  rintro _ ⟨w, hw, h, rfl⟩
  have hT : ∀ x ∈ w, x ∈ T := fun x hx => by
    refine Finset.mem_union.mpr ((h x hx).imp id fun h => ?_)
    exact Finset.mem_image.mpr ⟨_, h, inv_inv x⟩
  exact ⟨w.attach.map fun x => ⟨x.1, hT _ x.2⟩, by simpa,
    by simp [List.map_map, Function.comp_def]⟩

/-- The word `s^{e₀} t s^{e₁} t ⋯`. -/
def route : List Bool → List Lamp
  | [] => []
  | e :: l => (if e then [s, t] else [t]) ++ route l

lemma route_length (l : List Bool) : (route l).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [route]
  | cons e l ih => cases e <;> simp [route] <;> omega

lemma route_k (l : List Bool) : (route l).prod.k = l.length := by
  induction l with
  | nil => simp [route]
  | cons e l ih => cases e <;> simp [route, ih, s, t, add_comm]

lemma route_neg (l : List Bool) (i : ℤ) (hi : i < 0) : (route l).prod.f i = 0 := by
  induction l generalizing i with
  | nil => simp [route]
  | cons e l ih =>
    have := ih (i - 1) (by omega)
    cases e <;> simp [route, s, t, this, hi.ne']

/-- The product is `(f, n)` with `f(i) = e_i` for `0 ≤ i < n`. -/
lemma route_f (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (route l).prod.f i = if l[i] then 1 else 0 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons e l ih =>
    cases i with
    | zero =>
      have := route_neg l (-1) (by omega)
      cases e <;> simp [route, s, t, this]
    | succ i =>
      have := ih i (by simpa using hi)
      have h0 : (0 : ℤ) ≠ i + 1 := by omega
      cases e <;> simp [route, s, t, this, h0]

/-- These `2^n` elements are different, and each is a product of at most `2n` generators. -/
lemma many (n : ℕ) : 2 ^ n ≤ growth {s, t} (2 * n) := by
  let φ : (Fin n → Bool) → Lamp := fun e => (route (List.ofFn e)).prod
  have inj : Function.Injective φ := by
    intro e e' h
    funext i
    have h' := congrArg (fun p : Lamp => p.f (i : ℕ)) h
    simp only [φ] at h'
    rw [route_f _ _ (by simp), route_f _ _ (by simp)] at h'
    simp only [List.getElem_ofFn] at h'
    revert h'
    cases e i <;> cases e' i <;> simp
  have sub : Set.range φ ⊆ words {s, t} (2 * n) := by
    rintro _ ⟨e, rfl⟩
    refine ⟨route (List.ofFn e), by simpa using route_length (List.ofFn e), ?_, rfl⟩
    intro x hx
    left
    generalize List.ofFn e = l at hx
    induction l with
    | nil => simp [route] at hx
    | cons b l ih =>
      rcases List.mem_append.mp hx with h | h
      · cases b <;> simp at h <;> simp [h]
      · exact ih h
  have := Set.ncard_le_ncard sub (words_finite _ _)
  rw [← Set.image_univ, Set.ncard_image_of_injective _ inj, Set.ncard_univ] at this
  simpa [growth] using this

/-- Four elements are products of at most one generator. -/
lemma growth_one : growth {s, t} 1 = 4 := by
  have hs : s⁻¹ = s := by ext i <;> simp [s]
  have e : words {s, t} 1 = (({1, s, t, t⁻¹} : Finset Lamp) : Set Lamp) := by
    ext g
    constructor
    · rintro ⟨w, hw, h, rfl⟩
      match w, hw with
      | [], _ => simp
      | [x], _ =>
        have := h x (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton, inv_eq_iff_eq_inv, hs] at this
        simp; tauto
    · intro h
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨[], by simp, by simp, rfl⟩
      · exact ⟨[s], by simp, by simp, by simp⟩
      · exact ⟨[t], by simp, by simp, by simp⟩
      · exact ⟨[t⁻¹], by simp, by simp, by simp⟩
  unfold growth
  rw [e, Set.ncard_coe_finset]
  have k1 : (1 : Lamp).k = 0 := rfl
  have ks : s.k = 0 := rfl
  have kt : t.k = 1 := rfl
  have ki : (t⁻¹).k = -1 := rfl
  have a : (1 : Lamp) ≠ s := fun h => by
    have := congrArg (fun p : Lamp => p.f 0) h; simp [s] at this
  have b : (1 : Lamp) ≠ t := fun h => by simpa [k1, kt] using congrArg Lamp.k h
  have c : (1 : Lamp) ≠ t⁻¹ := fun h => by simpa [k1, ki] using congrArg Lamp.k h
  have d : s ≠ t := fun h => by simpa [ks, kt] using congrArg Lamp.k h
  have f : s ≠ t⁻¹ := fun h => by simpa [ks, ki] using congrArg Lamp.k h
  have g : t ≠ t⁻¹ := fun h => by
    have := congrArg Lamp.k h; rw [kt, ki] at this; omega
  simp [a, b, c, d, f, g]

/-- The bounds of the text. -/
lemma growth_lower (n : ℕ) (hn : 1 ≤ n) :
    (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ growth {s, t} n ∧
      ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n ≤ growth {s, t} n := by
  have first : (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ growth {s, t} n := by
    have h1 : growth {s, t} (2 * (n / 2)) ≤ growth {s, t} n :=
      Set.ncard_le_ncard (words_mono _ (Nat.mul_div_le n 2)) (words_finite _ _)
    have h2 := (many (n / 2)).trans h1
    have h3 : ((n : ℝ) - 1) / 2 ≤ (n / 2 : ℕ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by exact_mod_cast this
      linarith
    calc _ ≤ (2 : ℝ) ^ ((n / 2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
      _ = (2 : ℝ) ^ (n / 2) := Real.rpow_natCast _ _
      _ ≤ _ := by exact_mod_cast h2
  refine ⟨first, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  obtain rfl | h := hn.eq_or_lt
  · rw [growth_one]
    calc (2 : ℝ) ^ (1 / 4 * ((1 : ℕ) : ℝ)) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ _ := by norm_num
  · refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) first
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    linarith

/-- The claim that is refuted, for groups in `Type`. -/
def Claim : Prop := ∀ (G : Type) [Group G] (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
  (∃ c : ℝ, 1 < c ∧ ∀ n : ℕ, 1 ≤ n → c ^ n ≤ (growth S n : ℝ)) → ¬ Amen G

/-- The refutation in grp.amenable.false-growth.witness: the group is generated by `s` and `t`, it
is solvable and so amenable, and its growth is exponential. -/
theorem lamplighter :
    Subgroup.closure {s, t} = (⊤ : Subgroup Lamp) ∧ Group.IsSolvable Lamp ∧ Amen Lamp ∧
    (∀ n, 2 ^ n ≤ growth {s, t} (2 * n)) ∧ growth {s, t} 1 = 4 ∧
    (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ growth {s, t} n ∧
      ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ n ≤ growth {s, t} n) ∧ ¬ Claim := by
  have am : Amen Lamp := Solvable.solvable isSolvable
  refine ⟨generated, isSolvable, am, many, growth_one, growth_lower, fun claim => ?_⟩
  exact claim Lamp {s, t} (by simpa using generated)
    ⟨2 ^ (1 / 4 : ℝ), Real.one_lt_rpow (by norm_num) (by norm_num),
      fun n hn => (growth_lower n hn).2⟩ am

end

end Arche.Lessons.Amenable.FalseGrowth
