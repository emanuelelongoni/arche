import Mathlib

namespace Arche.Lessons.Products.IteratedWreathOfCp

open Finset

variable (p : ℕ)

/-- Source: grp.products.iterated-wreath-of-cp. Multiplication denotes addition of digits. -/
abbrev C := Multiplicative (ZMod p)

/-- Source: grp.products.iterated-wreath-of-cp. Index n denotes W_{n+1}. -/
def W : ℕ → Type
  | 0 => C p
  | n + 1 => RegularWreathProduct (W n) (C p)

/-- Source: grp.products.iterated-wreath-of-cp. Pointwise base and inverse shift in the product. -/
instance groupW (n : ℕ) : Group (W p n) := by
  induction n with
  | zero => exact inferInstanceAs (Group (C p))
  | succ n ih => exact inferInstanceAs (Group (RegularWreathProduct (W p n) (C p)))

/-- Source: grp.products.iterated-wreath-of-cp. Leading digit first. -/
abbrev X (n : ℕ) := Fin (n + 1) → C p

/-- Source: grp.products.iterated-wreath-of-cp. Index the function by the destination block. -/
def act : (n : ℕ) → W p n → X p n → X p n
  | 0, u, x =>
    let d : C p := u
    fun i => d * x i
  | n + 1, w, x =>
    let a : RegularWreathProduct (W p n) (C p) := w
    let s := a.right * x 0
    Fin.cons (α := fun _ => C p) s (act n (a.left s) (Fin.tail x))

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step action, identity. -/
theorem action_one (n : ℕ) (x : X p n) : act p n 1 x = x := by
  induction n with
  | zero =>
    change (fun i => (1 : C p) * x i) = x
    simp
  | succ n ih =>
    change Fin.cons (α := fun _ => C p) ((1 : C p) * x 0) (act p n 1 (Fin.tail x)) = x
    simp [ih]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step action, cancellation of the inverse shift
at the destination leaves the intermediate block. -/
theorem action (n : ℕ) (a b : W p n) (x : X p n) :
    act p n (a * b) x = act p n a (act p n b x) := by
  induction n with
  | zero =>
    change C p at a b
    change (fun i => a * b * x i) = fun i => a * (b * x i)
    simp [mul_assoc]
  | succ n ih =>
    change RegularWreathProduct (W p n) (C p) at a b
    change act p (n+1) (a * b) x = _
    simp only [act, RegularWreathProduct.mul_right, RegularWreathProduct.mul_left,
      Pi.mul_apply, Fin.cons_zero, Fin.tail_cons, mul_assoc, inv_mul_cancel_left, ih]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step action, package both laws. -/
instance actionW (n : ℕ) : MulAction (W p n) (X p n) where
  smul := act p n
  one_smul := action_one p n
  mul_smul := action p n

/-- Source: grp.products.iterated-wreath-of-cp. The permutation representation. -/
def rho (n : ℕ) := MulAction.toPermHom (W p n) (X p n)

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step faithful, first kill the shift, then each value. -/
theorem faithful (n : ℕ) : Function.Injective (rho p n) := by
  induction n with
  | zero =>
    apply (injective_iff_map_eq_one _).mpr
    intro w hw
    have h := congrFun (Equiv.congr_fun hw (1 : X p 0)) 0
    change C p at w
    change w * 1 = 1 at h
    exact (mul_one _).symm.trans h
  | succ n ih =>
    apply (injective_iff_map_eq_one _).mpr
    intro w hw
    change RegularWreathProduct (W p n) (C p) at w
    have h (t : C p) (y : X p n) :
        Fin.cons (α := fun _ => C p) (w.right * t) (act p n (w.left (w.right * t)) y) =
          Fin.cons (α := fun _ => C p) t y := by
      have e : act p (n+1) w (Fin.cons (α := fun _ => C p) t y) = Fin.cons (α := fun _ => C p) t y :=
        Equiv.congr_fun hw _
      simpa only [act, Fin.cons_zero, Fin.tail_cons] using e
    have hu : w.right = 1 := by simpa using congrFun (h 1 1) 0
    change w = (1 : RegularWreathProduct (W p n) (C p))
    apply RegularWreathProduct.ext
    · funext t
      apply ih
      rw [RegularWreathProduct.one_left, Pi.one_apply, map_one]
      apply Equiv.ext
      intro y
      change act p n (w.left t) y = y
      simpa only [Fin.tail_cons, hu, one_mul] using congrArg (Fin.tail (α := fun _ => C p)) (h t y)
    · exact hu

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step order, a single digit. -/
theorem digitCard [NeZero p] : Nat.card (C p) = p := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step order, count all pairs. -/
theorem order_step [NeZero p] (n : ℕ) :
    Nat.card (W p (n+1)) = p * Nat.card (W p n) ^ p := by
  change Nat.card (RegularWreathProduct (W p n) (C p)) = _
  rw [Nat.card_congr (RegularWreathProduct.equivProd _ _), Nat.card_prod,
    Nat.card_fun, digitCard, mul_comm]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step order, a_{k+1} = p a_k + 1. -/
theorem order [NeZero p] (n : ℕ) :
    Nat.card (W p n) = p ^ (∑ i ∈ range (n+1), p ^ i) := by
  induction n with
  | zero =>
    change Nat.card (C p) = p ^ (∑ i ∈ range 1, p ^ i)
    simp
  | succ n ih =>
    rw [order_step, ih, geom_sum_succ (n := n+1), pow_succ, pow_mul', mul_comm]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step order, multiply the sum by p - 1. -/
theorem quotient (hp : 1 < p) (k : ℕ) :
    ∑ i ∈ range k, p ^ i = (p^k - 1) / (p - 1) :=
  (Nat.div_eq_of_eq_mul_left (Nat.sub_pos_of_lt hp)
    (geom_sum_mul_of_one_le hp.le k).symm).symm

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step legendre, add the valuations of the factors. -/
theorem factorial_sum (m : ℕ) :
    (Nat.factorial m).factorization p = ∑ j ∈ Icc 1 m, j.factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply, ih, sum_Icc_succ_top (by omega), add_comm]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step legendre, retain precisely p, 2p, ..., mp. -/
theorem legendre_step (hp : p.Prime) (m : ℕ) :
    (Nat.factorial (p*m)).factorization p = m + (Nat.factorial m).factorization p := by
  let S := (Icc 1 m).image (fun j => p*j)
  have sub : S ⊆ Icc 1 (p*m) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj
    exact mem_Icc.mpr ⟨Nat.mul_pos hp.pos lo, Nat.mul_le_mul_left _ hi⟩
  rw [factorial_sum, factorial_sum]
  calc
    _ = ∑ x ∈ S, x.factorization p := by
      symm
      apply sum_subset sub
      intro x hx hn
      apply Nat.factorization_eq_zero_of_not_dvd
      rintro ⟨j, rfl⟩
      obtain ⟨lo, hi⟩ := mem_Icc.mp hx
      apply hn
      apply mem_image.mpr
      refine ⟨j, mem_Icc.mpr ⟨?_, (Nat.mul_le_mul_left_iff hp.pos).mp hi⟩, rfl⟩
      by_contra! h
      simp [show j = 0 by omega] at lo
    _ = ∑ j ∈ Icc 1 m, (1 + j.factorization p) := by
      unfold S
      rw [sum_image (by exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
      apply sum_congr rfl
      intro j hj
      have hj' : j ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hj).1
      rw [Nat.factorization_mul hp.ne_zero hj', Finsupp.add_apply, hp.factorization_self]
    _ = _ := by simp [sum_add_distrib]

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step legendre, b_0 = 0 and b_{k+1} = p^k + b_k. -/
theorem legendre (hp : p.Prime) (k : ℕ) :
    (Nat.factorial (p^k)).factorization p = ∑ i ∈ range k, p ^ i := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', legendre_step p hp, ih, geom_sum_succ']

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step sylow, full p-part and conjugacy on any labelling. -/
theorem sylow [hp : Fact p.Prime] (n : ℕ)
    (inj : Function.Injective (rho p n))
    (size : Nat.card (W p n) = p ^ (∑ i ∈ range (n+1), p ^ i))
    (val : (Nat.factorial (p^(n+1))).factorization p = ∑ i ∈ range (n+1), p ^ i) :
    (∃ P : Sylow p (Equiv.Perm (X p n)), P.toSubgroup = (rho p n).range) ∧
    ∀ P : Sylow p (Equiv.Perm (Fin (p^(n+1)))), Nonempty (P ≃* W p n) := by
  have points : Nat.card (X p n) = p^(n+1) := by
    rw [X, Nat.card_fun, Nat.card_fin, digitCard]
  constructor
  · refine ⟨Sylow.ofCard (rho p n).range ?_, rfl⟩
    rw [Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv, size, Nat.card_perm, points, val]
  · intro P
    let e := Finite.equivFinOfCardEq points
    let f := e.permCongrHom.toMonoidHom.comp (rho p n)
    have hf : Function.Injective f := (e.permCongrHom.comp_injective _).mpr inj
    let g := (MonoidHom.ofInjective hf).symm
    let Q : Sylow p (Equiv.Perm (Fin (p^(n+1)))) := Sylow.ofCard f.range (by
      rw [Nat.card_congr g.toEquiv, size, Nat.card_perm, Nat.card_fin, val])
    exact ⟨(P.equiv Q).trans g⟩


/-- Source: grp.products.iterated-wreath-of-cp. Digit j (zero based) uses exactly j input digits. -/
abbrev Data (n : ℕ) := (j : Fin (n+1)) → (Fin j.val → C p) → C p

/-- Source: grp.products.iterated-wreath-of-cp. The original, unshifted digits before j. -/
def before {n : ℕ} (x : X p n) (j : Fin (n+1)) (i : Fin j.val) : C p :=
  x ⟨i.val, i.isLt.trans j.isLt⟩

/-- Source: grp.products.iterated-wreath-of-cp. The digit formula, independent of the wreath action. -/
def digits (n : ℕ) (F : Data p n) (x : X p n) : X p n :=
  fun j => F j (before p x j) * x j

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Step triangular, both inclusions by induction. -/
theorem triangular (n : ℕ) : Set.range (act p n) = Set.range (digits p n) := by
  induction n with
  | zero =>
    apply Set.Subset.antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨fun _ _ => u, rfl⟩
    · rintro _ ⟨F, rfl⟩
      refine ⟨F 0 Fin.elim0, ?_⟩
      funext x j
      have hj : j = 0 := by omega
      subst j
      change F 0 Fin.elim0 * x 0 = F 0 (before p x 0) * x 0
      rw [show before p x 0 = Fin.elim0 by funext i; exact Fin.elim0 i]
  | succ n ih =>
    apply Set.Subset.antisymm
    · -- For input t, read the data of f(u+t).
      rintro _ ⟨w, rfl⟩
      change RegularWreathProduct (W p n) (C p) at w
      have h (s : C p) : ∃ G, digits p n G = act p n (w.left s) := by
        change act p n (w.left s) ∈ Set.range (digits p n)
        rw [← ih]
        exact Set.mem_range_self _
      choose G hG using h
      let F : Data p (n+1) := Fin.cases (fun _ => w.right)
        (fun j z => G (w.right * z (0 : Fin (j.val+1))) j (Fin.tail z))
      refine ⟨F, ?_⟩
      funext x i
      cases i using Fin.cases with
      | zero =>
        simp only [digits, act, Fin.cons_zero]
        rfl
      | succ j =>
        simp only [digits, F, Fin.cases_succ, act, Fin.cons_succ]
        exact congrFun (congrFun (hG (w.right * x 0)) (Fin.tail x)) j
    · -- To recover f(s), freeze the original first digit at s-u.
      rintro _ ⟨F, rfl⟩
      let u : C p := F 0 Fin.elim0
      let G (s : C p) : Data p n := fun j z =>
        F j.succ (Fin.cons (α := fun _ => C p) (u⁻¹ * s) z)
      have h (s : C p) : ∃ w, act p n w = digits p n (G s) := by
        change digits p n (G s) ∈ Set.range (act p n)
        rw [ih]
        exact Set.mem_range_self _
      choose f hf using h
      refine ⟨(⟨f, u⟩ : RegularWreathProduct (W p n) (C p)), ?_⟩
      funext x i
      cases i using Fin.cases with
      | zero =>
        simp only [act, Fin.cons_zero, digits, u]
        rw [show before p x 0 = Fin.elim0 by funext i; exact Fin.elim0 i]
      | succ j =>
        simp only [act, Fin.cons_succ, hf, digits, G, inv_mul_cancel_left]
        have e : Fin.cons (α := fun _ => C p) (x 0) (before p (Fin.tail x) j) =
            before p x j.succ := by
          funext i
          cases i using Fin.cases <;> simp [before, Fin.tail]
        rw [e]
        rfl


/-- Source: grp.products.iterated-wreath-of-cp. Parts 1–4 with k = n+1.
The image in the last clause is viewed as a set of functions, so the equality
also says that every digit formula is a permutation. -/
def Conclusion (n : ℕ) : Prop :=
  (∀ x, act p n 1 x = x) ∧
  (∀ a b x, act p n (a * b) x = act p n a (act p n b x)) ∧
  Function.Injective (rho p n) ∧ Nonempty (W p n ≃* (rho p n).range) ∧
  Nat.card (X p n) = p^(n+1) ∧
  Nat.card (W p n) = p ^ (∑ i ∈ range (n+1), p ^ i) ∧
  (∑ i ∈ range (n+1), p ^ i) = (p^(n+1) - 1) / (p - 1) ∧
  (Nat.factorial (p^(n+1))).factorization p = (∑ i ∈ range (n+1), p ^ i) ∧
  (∃ P : Sylow p (Equiv.Perm (X p n)), P.toSubgroup = (rho p n).range) ∧
  (∀ P : Sylow p (Equiv.Perm (Fin (p^(n+1)))), Nonempty (P ≃* W p n)) ∧
  Set.range (fun w x => rho p n w x) = Set.range (digits p n)

/-- Source: grp.products.iterated-wreath-of-cp.proof-compare-with-legendre. Assemble the six named steps in order. -/
theorem compareWithLegendre [hp : Fact p.Prime] (n : ℕ) : Conclusion p n := by
  -- action
  have laws := action p n
  -- faithful
  have inj := faithful p n
  -- order
  have size := order p n
  have closed := quotient p hp.out.one_lt (n+1)
  -- legendre
  have val := legendre p hp.out (n+1)
  -- sylow
  have sy := sylow p n inj size val
  -- triangular
  have maps := triangular p n
  refine ⟨action_one p n, laws, inj, ⟨MonoidHom.ofInjective inj⟩, ?_, size,
    closed, val, sy.1, sy.2, maps⟩
  rw [X, Nat.card_fun, Nat.card_fin, digitCard]

/-- Source: grp.products.iterated-wreath-of-cp. The faithful Sylow action and its triangular image. -/
theorem iteratedWreathOfCp [Fact p.Prime] (n : ℕ) : Conclusion p n :=
  compareWithLegendre p n

end Arche.Lessons.Products.IteratedWreathOfCp
