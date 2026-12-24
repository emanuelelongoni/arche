import Arche.Lessons.RealClosed.PlacesOfFunctions

/-! # The orders of the field `ℝ(X)` (x.logic.real.orders-of-functions.solution)

Step 1 is in the file `PlacesOfFunctions.lean`. -/

open Polynomial Filter Topology
namespace Arche.Lessons.RealClosed.OrdersOfFunctions
open Shared PlacesOfFunctions

/-! ### Step 2: there are no other orders -/

section OneOrder
variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [hR : IsRealClosed R]

/-- The sign of a function is determined by the signs of the constants and of the irreducible factors
of its numerator and denominator. -/
lemma sign_determined (σ τ : RatFunc R →*₀ SignType)
    (hC : ∀ c, σ (RatFunc.C c) = τ (RatFunc.C c))
    (hX : ∀ c, σ (RatFunc.X - RatFunc.C c) = τ (RatFunc.X - RatFunc.C c))
    (hq : ∀ u v, v ≠ 0 → σ ((RatFunc.X - RatFunc.C u) ^ 2 + RatFunc.C v ^ 2) =
      τ ((RatFunc.X - RatFunc.C u) ^ 2 + RatFunc.C v ^ 2)) (f : RatFunc R) : σ f = τ f := by
  have key : ∀ p : R[X], σ (algebraMap _ _ p) = τ (algebraMap _ _ p) := by
    intro p
    induction p using WfDvdMonoid.induction_on_irreducible with
    | zero => simp
    | unit p hu =>
      obtain ⟨c, -, rfl⟩ := isUnit_iff.1 hu
      simpa using hC c
    | mul p q _ hq' ih =>
      rw [map_mul, map_mul, map_mul, ih]
      congr 1
      rcases (Closed.irreducible_iff q).1 hq' with h1 | ⟨c, u, v, -, hv, rfl⟩
      · obtain ⟨α, hα, β, rfl⟩ := natDegree_eq_one.1 h1
        have : (C α * X + C β : R[X]) = C α * (X - C (-β / α)) := by
          rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hα, C_neg, sub_neg_eq_add]
        rw [this]
        simp only [map_mul, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X, hC, hX]
      · simp only [map_mul, map_add, map_pow, map_sub, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          hC, hq u v hv]
  rw [← RatFunc.num_div_denom f, map_div₀, map_div₀, key, key]

variable [LinearOrder (RatFunc R)] [IsStrictOrderedRing (RatFunc R)]

/-- The positive real numbers are positive, since they are squares. -/
lemma C_pos {c : R} (hc : 0 < c) : 0 < RatFunc.C c := by
  obtain ⟨r, hr⟩ := (Closed.nonneg_iff c).1 hc.le
  have h0 : RatFunc.C r ≠ 0 := (_root_.map_ne_zero _).2 (by rintro rfl; simp at hr; exact hc.ne hr)
  rw [← hr, map_pow]
  positivity

lemma C_strictMono : StrictMono (RatFunc.C : R → RatFunc R) := fun a b h => by
  have := C_pos (sub_pos.2 h)
  rw [map_sub] at this
  exact sub_pos.1 this

lemma sign_C (c : R) : SignType.sign (RatFunc.C c) = SignType.sign c := by
  rcases lt_trichotomy c 0 with h | rfl | h
  · rw [sign_neg h, sign_neg (by simpa using C_strictMono h)]
  · simp
  · rw [sign_pos h, sign_pos (C_pos h)]

omit [LinearOrder R] [IsStrictOrderedRing R] hR [LinearOrder (RatFunc R)]
  [IsStrictOrderedRing (RatFunc R)] in
lemma X_ne_C (c : R) : (RatFunc.X : RatFunc R) ≠ RatFunc.C c := fun h => by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C] at h
  exact Polynomial.X_ne_C c (RatFunc.algebraMap_injective R h)

open Classical in
omit [LinearOrder R] [IsStrictOrderedRing R] hR in
lemma sign_X_sub_C (c : R) : SignType.sign (RatFunc.X - RatFunc.C c : RatFunc R) =
    if RatFunc.C c < RatFunc.X then 1 else -1 := by
  split_ifs with h
  · exact sign_pos (sub_pos.2 h)
  · exact sign_neg (sub_neg.2 (lt_of_le_of_ne (not_lt.1 h) (X_ne_C c)))

omit [LinearOrder R] [IsStrictOrderedRing R] hR in
lemma lt_iff_sign (f g : RatFunc R) : f < g ↔ SignType.sign (g - f) = 1 := by
  rw [sign_eq_one_iff, sub_pos]

omit [LinearOrder R] [IsStrictOrderedRing R] hR in
lemma sign_quadratic (u v : R) (hv : v ≠ 0) :
    SignType.sign ((RatFunc.X - RatFunc.C u) ^ 2 + RatFunc.C v ^ 2 : RatFunc R) = 1 := by
  have h0 : RatFunc.C v ≠ 0 := (_root_.map_ne_zero _).2 hv
  exact sign_pos (by positivity)

/-- The set `A = {c : c < X}`. -/
def below (R : Type*) [Field R] [LinearOrder (RatFunc R)] : Set R :=
  {c | RatFunc.C c < (RatFunc.X : RatFunc R)}

omit [LinearOrder R] [IsStrictOrderedRing R] hR [IsStrictOrderedRing (RatFunc R)] in
lemma mem_below_iff {c : R} : c ∈ below R ↔ RatFunc.C c < (RatFunc.X : RatFunc R) := Iff.rfl

/-- `A` contains with `c` all smaller numbers. -/
lemma below_lower : ∀ c ∈ below R, ∀ b, b ≤ c → b ∈ below R := fun _ hc _ hb =>
  lt_of_le_of_lt (C_strictMono.monotone hb) hc

/-- `X - a` is positive and smaller than all positive constants exactly if `A = (-∞, a]`. -/
lemma near_iff (a : R) : (0 < (RatFunc.X - RatFunc.C a : RatFunc R) ∧
    ∀ c : R, 0 < c → RatFunc.X - RatFunc.C a < RatFunc.C c) ↔ below R = Set.Iic a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine Set.Subset.antisymm (fun b hb => ?_) (fun b hb => below_lower a (sub_pos.1 h1) b hb)
    by_contra h
    have h3 := h2 (b - a) (sub_pos.2 (not_le.1 h))
    rw [map_sub] at h3
    exact lt_asymm (sub_lt_sub_iff_right _ |>.1 h3) hb
  · intro h
    refine ⟨sub_pos.2 (mem_below_iff.1 (h ▸ Set.self_mem_Iic)), fun c hc => ?_⟩
    have h1 : a + c ∉ below R := by rw [h]; simpa using hc
    have h2 := lt_of_le_of_ne (not_lt.1 h1) (X_ne_C _)
    rw [map_add] at h2
    exact sub_lt_iff_lt_add'.2 h2

end OneOrder

/-- A set of real numbers that contains with `c` all smaller numbers is the set of a place. -/
lemma exists_place {A : Set ℝ} (hlow : ∀ c ∈ A, ∀ b, b ≤ c → b ∈ A) : ∃ s : Place, s.set = A := by
  rcases A.eq_empty_or_nonempty with h | hne
  · exact ⟨.bot, h.symm⟩
  by_cases hb : BddAbove A
  · have hlt : ∀ b, b < sSup A → b ∈ A := fun b hb' => by
      obtain ⟨c, hc, h⟩ := exists_lt_of_lt_csSup hne hb'
      exact hlow c hc b h.le
    by_cases ha : sSup A ∈ A
    · exact ⟨.right (sSup A), Set.ext fun b => ⟨hlow _ ha b, le_csSup hb⟩⟩
    · exact ⟨.left (sSup A), Set.ext fun b => ⟨hlt b, fun h =>
        lt_of_le_of_ne (le_csSup hb h) fun h' => ha (h' ▸ h)⟩⟩
  · refine ⟨.top, (Set.eq_univ_of_forall fun b => ?_).symm⟩
    obtain ⟨c, hc, h⟩ := not_bddAbove_iff.1 hb b
    exact hlow c hc b h.le

/-- For the order of the place `s` the set `A` is the one of `s`. -/
lemma below_eq {o : LinearOrder (RatFunc ℝ)} {s : Place} (h : Belongs o s) :
    @below ℝ _ o = s.set := by
  ext c
  rw [← s.eventually_lt_iff]
  refine (h _ _).trans (eventually_congr ?_)
  filter_upwards [val_add s RatFunc.X (RatFunc.C (-c))] with x hx
  have hX : val x RatFunc.X = x := by simp [val]
  rw [val_C, hX, map_neg, ← sub_eq_add_neg] at hx
  rw [hx]
  constructor <;> intro h <;> linarith

/-- An order is determined by the set `A`. -/
lemma order_determined (o₁ o₂ : LinearOrder (RatFunc ℝ))
    (h₁ : @IsStrictOrderedRing _ _ o₁.toPartialOrder)
    (h₂ : @IsStrictOrderedRing _ _ o₂.toPartialOrder) (h : @below ℝ _ o₁ = @below ℝ _ o₂)
    (f g : RatFunc ℝ) : o₁.lt f g ↔ o₂.lt f g := by
  classical
  have hs := sign_determined (@signHom _ _ o₁ h₁) (@signHom _ _ o₂ h₂)
    (fun c => (@sign_C ℝ _ _ _ _ o₁ h₁ c).trans (@sign_C ℝ _ _ _ _ o₂ h₂ c).symm)
    (fun c => ((@sign_X_sub_C ℝ _ o₁ h₁ c).trans (by
      have : o₁.lt (RatFunc.C c) RatFunc.X ↔ o₂.lt (RatFunc.C c) RatFunc.X := Set.ext_iff.1 h c
      simp only [this])).trans (@sign_X_sub_C ℝ _ o₂ h₂ c).symm)
    (fun u v hv => (@sign_quadratic ℝ _ o₁ h₁ u v hv).trans
      (@sign_quadratic ℝ _ o₂ h₂ u v hv).symm) (g - f)
  exact (@lt_iff_sign ℝ _ o₁ h₁ f g).trans
    ((Eq.congr_left hs).trans (@lt_iff_sign ℝ _ o₂ h₂ f g).symm)

/-- Every order belongs to exactly one place. -/
lemma existsUnique_place (o : LinearOrder (RatFunc ℝ))
    (ho : @IsStrictOrderedRing _ _ o.toPartialOrder) : ∃! s, Belongs o s := by
  obtain ⟨s, hs⟩ := exists_place (@below_lower ℝ _ _ _ _ o ho)
  obtain ⟨o', ho', h'⟩ := exists_order s
  refine ⟨s, fun f g => ?_, fun t ht => Place.set_injective ((below_eq ht).symm.trans hs.symm)⟩
  exact (order_determined o o' ho ho' (hs.symm.trans (below_eq h').symm) f g).trans (h' f g)

lemma belongs_iff {o : LinearOrder (RatFunc ℝ)} (ho : @IsStrictOrderedRing _ _ o.toPartialOrder)
    (s : Place) : Belongs o s ↔ @below ℝ _ o = s.set := by
  refine ⟨below_eq, fun h => ?_⟩
  obtain ⟨t, ht, -⟩ := existsUnique_place o ho
  rwa [← Place.set_injective ((below_eq ht).symm.trans h)]

/-- x.logic.real.orders-of-functions.solution. Each place `s` among `∞`, `-∞`, `a⁺`, `a⁻` has an order
of `ℝ(X)`, in which `f < g` means that `g(x) - f(x) > 0` for all `x` near `s`; each order belongs to
exactly one place. `X` is larger than all real numbers exactly in the order of `∞`, and `X - 3` is
positive, but smaller than all positive real numbers, exactly in the order of `3⁺`. -/
theorem ordersOfFunctions :
    (∀ s : Place, ∃ o : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o.toPartialOrder ∧
      ∀ f g : RatFunc ℝ, o.lt f g ↔ ∀ᶠ x in s.filter, 0 < (g - f).eval (RingHom.id ℝ) x) ∧
    ∀ o : LinearOrder (RatFunc ℝ), @IsStrictOrderedRing _ _ o.toPartialOrder →
      (∃! s : Place, ∀ f g : RatFunc ℝ,
        o.lt f g ↔ ∀ᶠ x in s.filter, 0 < (g - f).eval (RingHom.id ℝ) x) ∧
      ((∀ c : ℝ, o.lt (RatFunc.C c) RatFunc.X) ↔ Belongs o .top) ∧
      (o.lt 0 (RatFunc.X - RatFunc.C 3) ∧
        (∀ c : ℝ, 0 < c → o.lt (RatFunc.X - RatFunc.C 3) (RatFunc.C c)) ↔
          Belongs o (.right 3)) := by
  refine ⟨exists_order, fun o ho => ⟨existsUnique_place o ho, ?_, ?_⟩⟩
  · rw [belongs_iff ho]
    exact (Set.eq_univ_iff_forall (s := @below ℝ _ o)).symm
  · rw [belongs_iff ho]
    exact @near_iff ℝ _ _ _ _ o ho 3

end Arche.Lessons.RealClosed.OrdersOfFunctions
