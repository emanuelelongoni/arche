import Arche.Lessons.Cells.Alexander
import Arche.Lessons.Knots.Colouring

/-! `top.knots.alexander.proof`, steps 4 and 5: the values at `1` and `-1`, and the trefoil. -/

set_option autoImplicit false

namespace Arche.Lessons.Cells.Alexander
open Arche.Lessons.Knots Diagram Colouring
open AlexanderModule KnotPlane
open scoped LaurentPolynomial Matrix
open LaurentPolynomial (T)

/-- The value of a Laurent polynomial at `u = 1` or `u = -1`. -/
noncomputable def val (u : ℤˣ) : Λ →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) u

lemma val_t (u : ℤˣ) : val u t = u := by
  have := LaurentPolynomial.eval₂_T (RingHom.id ℤ) u 1
  rw [zpow_one] at this
  exact this

variable {V : Type} [Fintype V] (K : KnotDiagram V)
noncomputable section
open Classical

/-- The equation of the crossing `v` after the substitution `ψ`. -/
lemma row_eval {F : Type*} [CommRing F] (ψ : Λ →+* F) (f : K.Arc → F) (v : V) :
    ∑ a, ψ (row K v a) * f a = if K.sign v
      then f (K.start v) - (ψ t * f (K.incoming v) + (1 - ψ t) * f (K.upper v))
      else f (K.incoming v) - (ψ t * f (K.start v) + (1 - ψ t) * f (K.upper v)) := by
  have e : ∀ b, ∑ a, ψ ((Pi.single b 1 : K.Arc → Λ) a) * f a = f b := fun b => by
    rw [Finset.sum_eq_single b (fun a _ h => by simp [h]) (by simp)]; simp
  unfold row
  split_ifs <;> simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_add, map_mul,
    sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, e,
    one_mul]

/-- Step 4. Over a field the determinant is zero if and only if there is a solution that is not constant:
the rank is less than `c-1`. -/
theorem zero_iff {F : Type*} [Field F] (ψ : Λ →+* F) (s : V ≃ K.Arc) (v₀ : V) : ψ (minor K s v₀) = 0 ↔
    ∃ f : K.Arc → F, (∀ v, ∑ a, ψ (row K v a) * f a = 0) ∧ ¬ ∀ a b, f a = f b := by
  have e : ψ (minor K s v₀) = (((sq K s).updateRow v₀ (Pi.single v₀ 1)).map ψ).det := by
    rw [minor_eq, Matrix.adjugate_apply, RingHom.map_det]; rfl
  rw [e, ← Matrix.exists_mulVec_eq_zero_iff]
  have at0 : ∀ g : V → F, (((sq K s).updateRow v₀ (Pi.single v₀ 1)).map ψ *ᵥ g) v₀ = g v₀ := fun g => by
    change ∑ y, ψ ((sq K s).updateRow v₀ (Pi.single v₀ 1) v₀ y) * g y = _
    rw [Matrix.updateRow_self, Finset.sum_eq_single v₀ (fun a _ h => by simp [h]) (by simp)]
    simp
  have atv : ∀ g : V → F, ∀ v, v ≠ v₀ → (((sq K s).updateRow v₀ (Pi.single v₀ 1)).map ψ *ᵥ g) v =
      ∑ a, ψ (row K v a) * g (s.symm a) := fun g v hv => by
    change ∑ y, ψ ((sq K s).updateRow v₀ (Pi.single v₀ 1) v y) * g y = _
    rw [Matrix.updateRow_ne hv, ← Equiv.sum_comp s]
    simp [sq]
  constructor
  · rintro ⟨g, hg, h⟩
    have h0 : g v₀ = 0 := by rw [← at0 g, h]; rfl
    have hv : ∀ v, v ≠ v₀ → ∑ a, ψ (row K v a) * g (s.symm a) = 0 := fun v hv => by
      rw [← atv g v hv, h]; rfl
    refine ⟨g ∘ s.symm, fun v => ?_, fun hc => hg (funext fun v => ?_)⟩
    · by_cases hv' : v = v₀
      · -- the left out row is a combination of the others
        subst hv'
        obtain ⟨k, hk, hr⟩ := rows_relation K
        have : ∑ w, ψ (k w) * ∑ a, ψ (row K w a) * g (s.symm a) = 0 := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun a _ => ?_
          have := congrArg ψ (congrFun hr a)
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Pi.zero_apply, map_zero] at this
          simp only [← mul_assoc]
          rw [← Finset.sum_mul, this, zero_mul]
        rw [Finset.sum_eq_single v (fun w _ hw => by rw [hv w hw, mul_zero]) (by simp)] at this
        exact (mul_eq_zero.mp this).resolve_left ((hk v).map ψ).ne_zero
      · exact hv v hv'
    · have := hc (s v) (s v₀)
      simpa [h0] using this
  · rintro ⟨f, hf, hn⟩
    refine ⟨fun v => f (s v) - f (s v₀), fun h => hn fun a b => ?_, funext fun v => ?_⟩
    · have ha := congrFun h (s.symm a)
      have hb := congrFun h (s.symm b)
      simp only [Equiv.apply_symm_apply, Pi.zero_apply] at ha hb
      linear_combination ha - hb
    · by_cases hv : v = v₀
      · subst hv; rw [at0]; simp
      · rw [atv _ v hv]
        have := congrArg ψ (row_sum K v)
        rw [map_sum, map_zero] at this
        simp only [Equiv.apply_symm_apply, mul_sub, Finset.sum_sub_distrib, hf v, ← Finset.sum_mul, this]
        simp

/-- The crossing whose lower passage comes before that of `v` along the knot. -/
def before (v : V) : V := K.origin (K.next.symm (v, false))

lemma start_before (v : V) : K.start (before K v) = K.incoming v := K.arcs.right_inv (K.incoming v)

/-- The order along the knot: going back from any crossing one comes to `v₀`. -/
lemma reaches (v₀ v : V) : ∃ n : ℕ, (before K)^[n] v = v₀ := by
  have h : ∀ p, (∃ n : ℕ, (before K)^[n] (K.origin p) = v₀) → ∃ n : ℕ, (before K)^[n] (K.origin (K.next p)) = v₀ := by
    rintro p ⟨n, hn⟩
    rcases hq : K.next p with ⟨w, _ | _⟩
    · refine ⟨n + 1, ?_⟩
      have : before K w = K.origin p := by rw [before, ← hq, Equiv.symm_apply_apply]
      rw [K.origin_under, Function.iterate_succ_apply, this, hn]
    · refine ⟨n, ?_⟩
      rw [K.origin_over _ rfl, ← hq, Equiv.symm_apply_apply, hn]
  obtain ⟨m, hm⟩ := K.single (v₀, false) (v, false)
  have : ∀ m : ℕ, ∃ n : ℕ, (before K)^[n] (K.origin ((K.next ^ m) (v₀, false))) = v₀ := fun m => by
    induction m with
    | zero => exact ⟨0, K.origin_under v₀⟩
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact h _ ih
  have := this m
  rwa [hm, K.origin_under] at this

/-- Part (c). For `t = 1` the row of `v` is, up to the sign, the difference of the arcs before and after `v`.
Without the row and the column of `v₀` the matrix is triangular for the order along the knot, with `±1` on
the diagonal. -/
theorem value_one (s : V ≃ K.Arc) (v₀ : V) : val 1 (minor K s v₀) = 1 ∨ val 1 (minor K s v₀) = -1 := by
  rw [← Int.isUnit_iff]
  refine ((minors_associated K s K.arcs v₀ v₀).map (val 1)).isUnit_iff.mpr ?_
  let ε : V → ℤ := fun v => if K.sign v then 1 else -1
  have hε : ∀ v, IsUnit (ε v) := fun v => by simp only [ε]; split_ifs <;> simp
  let N : Matrix {x // x ≠ v₀} {x // x ≠ v₀} ℤ := fun i j =>
    ε i * ((if j.1 = i then 1 else 0) - if j.1 = before K i then 1 else 0)
  have hN : val 1 (minor K K.arcs v₀) = N.det := by
    unfold minor
    rw [RingHom.map_det]
    congr 1
    ext i j
    change val 1 (row K i.1 (K.start j.1)) = _
    have hs : ∀ v, (Pi.single (K.start v) 1 : K.Arc → Λ) (K.start j.1) = if j.1 = v then 1 else 0 := fun v => by
      rw [Pi.single_apply]
      exact if_congr K.arcs.injective.eq_iff rfl rfl
    simp only [N, ε, row, ← start_before]
    split_ifs with h
    all_goals
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs, map_sub, map_add, map_mul, val_t,
        map_one, apply_ite (val 1), map_zero]
      simp_all
  rw [hN]
  -- the number of steps back to `v₀`
  let d : V → ℕ := fun v => Nat.find (reaches K v₀ v)
  have hd : ∀ v, v ≠ v₀ → d (before K v) < d v := fun v hv => by
    have h1 : d v ≠ 0 := fun h => hv ((Nat.find_eq_zero (reaches K v₀ v)).mp h)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h1
    have h2 := Nat.find_spec (reaches K v₀ v)
    change (before K)^[d v] v = v₀ at h2
    rw [hn, Function.iterate_succ_apply] at h2
    rw [hn]
    exact Nat.lt_succ_of_le (Nat.find_min' _ h2)
  have tri : N.BlockTriangular fun i => OrderDual.toDual (d i.1) := by
    intro i j hij
    have hij' : d i.1 < d j.1 := hij
    have h1 : j.1 ≠ i.1 := fun h => by rw [h] at hij'; exact lt_irrefl _ hij'
    have h2 : j.1 ≠ before K i.1 := fun h => by rw [h] at hij'; exact lt_asymm hij' (hd i.1 i.2)
    simp [N, h1, h2]
  rw [tri.det]
  refine IsUnit.prod_iff.mpr fun a _ => ?_
  have diag : N.toSquareBlock (fun i => OrderDual.toDual (d i.1)) a = Matrix.diagonal fun i => ε i.1.1 := by
    ext i j
    change ε i.1.1 * ((if j.1.1 = i.1.1 then 1 else 0) - if j.1.1 = before K i.1.1 then 1 else 0) = _
    have hij : d i.1.1 = d j.1.1 := OrderDual.toDual.injective (i.2.trans j.2.symm)
    have h2 : j.1.1 ≠ before K i.1.1 := fun h => by
      rw [h] at hij; exact (hd _ i.1.2).ne' hij
    by_cases h : i = j
    · subst h; simp [h2]
    · have h1 : j.1.1 ≠ i.1.1 := fun h' => h (Subtype.ext (Subtype.ext h'.symm))
      simp [h1, h2, h]
  rw [diag, Matrix.det_diagonal]
  exact IsUnit.prod_iff.mpr fun i _ => hε _

/-- Part (d). -/
theorem value_neg_one (p : ℕ) (hp : p.Prime) (s : V ≃ K.Arc) (v : V) :
    (∃ f : Colors p K.code, ¬ ∀ a b, f.1 a = f.1 b) ↔ (p : ℤ) ∣ val (-1) (minor K s v) := by
  have := Fact.mk hp
  let ψ : Λ →+* ZMod p := (Int.castRingHom (ZMod p)).comp (val (-1))
  have ht : ψ t = -1 := by simp [ψ, val_t]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine Iff.trans ?_ (zero_iff K ψ s v).symm
  have key : ∀ f : K.Arc → ZMod p, Valid fox K.code f ↔ ∀ v, ∑ a, ψ (row K v a) * f a = 0 := fun f => by
    unfold Valid KnotDiagram.code
    simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies]
    refine forall_congr' fun v => ?_
    rw [row_eval, ht]
    change 2 * f (K.upper v) - f (K.incoming v) = f (K.start v) ↔ _
    split_ifs
    · constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
    · constructor <;> intro h
      · linear_combination -h
      · linear_combination -h
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f.1, (key _).mp f.2, hf⟩
  · rintro ⟨f, h, hf⟩; exact ⟨⟨f, (key _).mpr h⟩, hf⟩
end
end Arche.Lessons.Cells.Alexander
