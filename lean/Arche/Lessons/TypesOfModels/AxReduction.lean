import Arche.Lessons.CommutativeRings.WeakNullstellensatz
import Arche.Lessons.CommutativeRings.Zariski

namespace Arche.Lessons.TypesOfModels.AxReduction
open MvPolynomial Arche.Lessons.CommutativeRings

variable {n : ℕ}

/-- The variables `x`, `y` and `t`. -/
abbrev Vars (n : ℕ) := (Fin n ⊕ Fin n) ⊕ Unit

section
variable {A : Type*} [CommRing A]

/-- `f(x)` and `f(y)` as polynomials in `x, y, t`. -/
noncomputable def atX (p : MvPolynomial (Fin n) A) : MvPolynomial (Vars n) A :=
  rename (fun i => .inl (.inl i)) p
noncomputable def atY (p : MvPolynomial (Fin n) A) : MvPolynomial (Vars n) A :=
  rename (fun i => .inl (.inr i)) p

/-- `t (x_i - y_i) - 1`. -/
noncomputable def apart (A : Type*) [CommRing A] (i : Fin n) : MvPolynomial (Vars n) A :=
  X (.inr ()) * (X (.inl (.inl i)) - X (.inl (.inr i))) - 1

/-- The first identity, a certificate that the value `b` is missing. -/
def Missing (f : Fin n → MvPolynomial (Fin n) A) (b : Fin n → A)
    (h : Fin n → MvPolynomial (Fin n) A) : Prop :=
  1 = ∑ j, (f j - C (b j)) * h j

/-- The second identities, a certificate of injectivity. -/
def Separates (f : Fin n → MvPolynomial (Fin n) A)
    (g : Fin n → Fin n → MvPolynomial (Vars n) A) (u : Fin n → MvPolynomial (Vars n) A) : Prop :=
  ∀ i, 1 = ∑ j, (atX (f j) - atY (f j)) * g i j + apart A i * u i

variable {B : Type*} [CommRing B] (π : A →+* B)
  {f : Fin n → MvPolynomial (Fin n) A} {b : Fin n → A} {h : Fin n → MvPolynomial (Fin n) A}
  {g : Fin n → Fin n → MvPolynomial (Vars n) A} {u : Fin n → MvPolynomial (Vars n) A}

lemma map_atX (p : MvPolynomial (Fin n) A) : map π (atX p) = atX (map π p) := map_rename _ _ _
lemma map_atY (p : MvPolynomial (Fin n) A) : map π (atY p) = atY (map π p) := map_rename _ _ _
lemma map_apart (i : Fin n) : map π (apart A i) = apart B i := by simp [apart]

/-- Reducing the first identity. -/
lemma Missing.map (H : Missing f b h) :
    Missing (fun j => MvPolynomial.map π (f j)) (fun j => π (b j))
      (fun j => MvPolynomial.map π (h j)) := by
  have := congrArg (MvPolynomial.map π) H
  simpa [Missing] using this

/-- Reducing the second identities. -/
lemma Separates.map (H : Separates f g u) :
    Separates (fun j => MvPolynomial.map π (f j)) (fun i j => MvPolynomial.map π (g i j))
      (fun i => MvPolynomial.map π (u i)) := by
  intro i
  have := congrArg (MvPolynomial.map π) (H i)
  simpa [map_atX, map_atY, map_apart] using this

/-- An identity over a larger ring is one over the smaller ring. -/
lemma Missing.descend (inj : Function.Injective π)
    (H : Missing (fun j => MvPolynomial.map π (f j)) (fun j => π (b j))
      (fun j => MvPolynomial.map π (h j))) : Missing f b h := by
  apply map_injective π inj
  simpa [Missing] using H

lemma Separates.descend (inj : Function.Injective π)
    (H : Separates (fun j => MvPolynomial.map π (f j)) (fun i j => MvPolynomial.map π (g i j))
      (fun i => MvPolynomial.map π (u i))) : Separates f g u := by
  intro i
  apply map_injective π inj
  simpa [map_atX, map_atY, map_apart] using H i
end

section
variable {k : Type*} [Field k]

/-- Step 1. The weak Nullstellensatz gives both kinds of identities. -/
theorem identities [IsAlgClosed k] (f : Fin n → MvPolynomial (Fin n) k) (b : Fin n → k)
    (inj : Function.Injective fun (x : Fin n → k) j => eval x (f j))
    (miss : ∀ x : Fin n → k, (fun j => eval x (f j)) ≠ b) :
    (∃ h, Missing f b h) ∧ ∃ g u, Separates f g u := by
  constructor
  · obtain ⟨h, e⟩ := WeakNullstellensatz.weak.2 n (fun j => f j - C (b j)) (by
      rintro ⟨x, hx⟩
      refine miss x (funext fun j => ?_)
      have := hx j
      rw [aeval_eq_eval] at this
      simpa [sub_eq_zero] using this)
    exact ⟨h, e.symm⟩
  · have (i : Fin n) : ∃ (g : Fin n → MvPolynomial (Vars n) k) (u : MvPolynomial (Vars n) k),
        1 = ∑ j, (atX (f j) - atY (f j)) * g j + apart k i * u := by
      obtain ⟨h, e⟩ := WeakNullstellensatz.weak.2 (n + 1)
        (Fin.snoc (fun j => atX (f j) - atY (f j)) (apart k i) :
          Fin (n + 1) → MvPolynomial (Vars n) k) (by
        rintro ⟨a, ha⟩
        let x : Fin n → k := fun l => a (.inl (.inl l))
        let y : Fin n → k := fun l => a (.inl (.inr l))
        have xy : x = y := inj (funext fun j => by
          have := ha j.castSucc
          rw [Fin.snoc_castSucc, aeval_eq_eval] at this
          simp only [atX, atY, map_sub, eval_rename, sub_eq_zero] at this
          exact this)
        have := ha (Fin.last n)
        rw [Fin.snoc_last, aeval_eq_eval] at this
        have eq : a (.inl (.inl i)) = a (.inl (.inr i)) := congrFun xy i
        simp [apart, eq] at this)
      refine ⟨fun j => h j.castSucc, h (Fin.last n), ?_⟩
      rw [Fin.sum_univ_castSucc] at e
      simpa using e.symm
    choose g u e using this
    exact ⟨g, u, e⟩

/-- Step 3, the end. Over a finite field both certificates cannot exist together. -/
theorem finiteField {F : Type*} [Field F] [Finite F] {f : Fin n → MvPolynomial (Fin n) F}
    {b : Fin n → F} {h : Fin n → MvPolynomial (Fin n) F}
    {g : Fin n → Fin n → MvPolynomial (Vars n) F} {u : Fin n → MvPolynomial (Vars n) F}
    (one : Missing f b h) (two : Separates f g u) : False := by
  have inj : Function.Injective fun (x : Fin n → F) j => eval x (f j) := by
    intro x y e
    by_contra ne
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    have := congrArg (eval (Sum.elim (Sum.elim x y) fun _ => (x i - y i)⁻¹)) (two i)
    have e' (j) : eval x (f j) = eval y (f j) := congrFun e j
    have inv : (x i - y i)⁻¹ * (x i - y i) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hi)
    simp [atX, atY, apart, eval_rename, Function.comp_def, e', inv] at this
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp inj b
  have := congrArg (eval x) one
  have e (j) : eval x (f j) = b j := congrFun hx j
  simp [e] at this
end

/-- Every element of `ℤ[1/N]` becomes an integer after multiplication by a power of `N`. -/
lemma clear {N : ℕ} (hN : N ≠ 0) {c : ℚ} (hc : c ∈ Algebra.adjoin ℤ {(N : ℚ)⁻¹}) :
    ∃ (e : ℕ) (z : ℤ), (N : ℚ) ^ e * c = z := by
  have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN
  induction hc using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨1, 1, by simp [hN']⟩
  | algebraMap r => exact ⟨0, r, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨e, z, h⟩ := hx
    obtain ⟨e', z', h'⟩ := hy
    refine ⟨e + e', N ^ e' * z + N ^ e * z', ?_⟩
    push_cast
    rw [← h, ← h']; ring
  | mul x y _ _ hx hy =>
    obtain ⟨e, z, h⟩ := hx
    obtain ⟨e', z', h'⟩ := hy
    refine ⟨e + e', z * z', ?_⟩
    push_cast
    rw [← h, ← h']; ring

/-- `ℤ[1/N]` is not a field: a prime that does not divide `N` is not invertible in it. -/
lemma notField {N : ℕ} (hN : N ≠ 0) : ¬ IsField (Algebra.adjoin ℤ {(N : ℚ)⁻¹}) := by
  intro fld
  obtain ⟨q, big, hq⟩ := Nat.exists_infinite_primes (N + 1)
  have no : ¬ q ∣ N := fun d => by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hN) d; omega
  have ne : ((q : ℕ) : Algebra.adjoin ℤ {(N : ℚ)⁻¹}) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    push_cast at this
    exact hq.ne_zero (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := fld.mul_inv_cancel ne
  obtain ⟨e, z, hz⟩ := clear hN c.property
  have h1 : (q : ℚ) * c = 1 := by
    have := congrArg Subtype.val hc
    push_cast at this
    exact this
  have h2 : ((N ^ e : ℕ) : ℤ) = q * z := by
    have : ((N : ℚ) ^ e) = q * z := by rw [← hz, mul_left_comm, h1, mul_one]
    exact_mod_cast this
  have : (q : ℤ) ∣ ((N ^ e : ℕ) : ℤ) := ⟨z, h2⟩
  exact no (hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp this))

/-- Step 2, characteristic zero. -/
lemma notZero (F : Type*) [Field F] [CharZero F] [Algebra.FiniteType ℤ F] : False := by
  classical
  have : Algebra.FiniteType ℚ F := Algebra.FiniteType.of_restrictScalars_finiteType ℤ ℚ F
  have : Module.Finite ℚ F := Zariski.byArtinTate _ _
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℤ F).out
  -- a common denominator of the coefficients
  let c : Finset ℚ := s.biUnion fun a => (minpoly ℚ a).coeffs
  let N := ∏ r ∈ c, r.den
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ => r.den_ne_zero
  let A := Algebra.adjoin ℤ {(N : ℚ)⁻¹}
  have mem (r) (hr : r ∈ c) : r ∈ A := by
    obtain ⟨m, hm⟩ : r.den ∣ N := Finset.dvd_prod_of_mem _ hr
    have : r = ((r.num * m : ℤ) : ℚ) * (N : ℚ)⁻¹ := by
      have h1 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
      have h2 : (m : ℚ) ≠ 0 := by
        rintro h
        have : m = 0 := by exact_mod_cast h
        exact hN (by rw [hm, this, mul_zero])
      rw [hm]; push_cast
      field_simp
      exact r.mul_den_eq_num
    rw [this]
    exact A.mul_mem (A.intCast_mem _) (Algebra.subset_adjoin rfl)
  have gen (a) (ha : a ∈ s) : IsIntegral A a := by
    have lift : minpoly ℚ a ∈ Polynomial.lifts (algebraMap A ℚ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro i
      by_cases z : (minpoly ℚ a).coeff i = 0
      · exact ⟨0, by rw [z, map_zero]⟩
      · exact ⟨⟨_, mem _ (Finset.mem_biUnion.mpr ⟨a, ha, Polynomial.coeff_mem_coeffs z⟩)⟩, rfl⟩
    have mon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) a)
    obtain ⟨p, hp, _, pm⟩ := Polynomial.lifts_and_degree_eq_and_monic lift mon
    refine ⟨p, pm, ?_⟩
    rw [IsScalarTower.algebraMap_eq A ℚ F, ← Polynomial.eval₂_map, hp]
    exact minpoly.aeval ℚ a
  have int : Algebra.IsIntegral A F := by
    refine ⟨fun x => ?_⟩
    have : x ∈ Algebra.adjoin ℤ (s : Set F) := by rw [hs]; trivial
    have le : Algebra.adjoin ℤ (s : Set F) ≤ (integralClosure A F).restrictScalars ℤ :=
      Algebra.adjoin_le gen
    exact le this
  have inj : Function.Injective (algebraMap A F) := by
    rw [IsScalarTower.algebraMap_eq A ℚ F]
    exact (algebraMap ℚ F).injective.comp Subtype.val_injective
  exact notField hN (isField_of_isIntegral_of_isField inj (Field.toIsField F))

/-- Step 2. A field that is generated as a ring by finitely many elements is finite. -/
lemma finite (F : Type*) [Field F] [Algebra.FiniteType ℤ F] : Finite F := by
  obtain ⟨p, hp⟩ := CharP.exists F
  rcases CharP.char_is_prime_or_zero F p with h | rfl
  · have : Fact p.Prime := ⟨h⟩
    let _ : Algebra (ZMod p) F := ZMod.algebra _ p
    have : Algebra.FiniteType (ZMod p) F :=
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ (ZMod p) _
    have : Module.Finite (ZMod p) F := Zariski.byArtinTate _ _
    exact Module.finite_of_finite (ZMod p)
  · have : CharZero F := CharP.charP_to_charZero _
    exact (notZero F).elim

/-- Step 2, for a finitely generated ring and a maximal ideal. -/
theorem residue (R : Type*) [CommRing R] [Algebra.FiniteType ℤ R] (m : Ideal R)
    [hm : m.IsMaximal] : Finite (R ⧸ m) := by
  have : Algebra.FiniteType ℤ (R ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  refine @finite (R ⧸ m) _ ?_
  convert this
  exact Subsingleton.elim _ _

/-- logic.types.ax.proof-by-reduction, for every algebraically closed field. -/
theorem surjective {k : Type*} [Field k] [IsAlgClosed k] (f : Fin n → MvPolynomial (Fin n) k)
    (inj : Function.Injective fun (x : Fin n → k) j => eval x (f j)) :
    Function.Surjective fun (x : Fin n → k) j => eval x (f j) := by
  classical
  by_contra no
  obtain ⟨b, hb⟩ := not_forall.mp no
  obtain ⟨⟨h, one⟩, g, u, two⟩ := identities f b inj fun x e => hb ⟨x, e⟩
  -- the ring generated by all coefficients
  let s : Finset k := (Finset.univ.biUnion fun j => (f j).coeffs) ∪ Finset.univ.image b ∪
    (Finset.univ.biUnion fun j => (h j).coeffs) ∪
    (Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (g i j).coeffs) ∪
    Finset.univ.biUnion fun i => (u i).coeffs
  let R := Algebra.adjoin ℤ (s : Set k)
  have fin : Algebra.FiniteType ℤ R := (Subalgebra.fg_iff_finiteType _).mp ⟨s, rfl⟩
  have down {σ : Type} (p : MvPolynomial σ k) (hp : p.coeffs ⊆ s) :
      ∃ p' : MvPolynomial σ R, map (algebraMap R k) p' = p := by
    refine (mem_range_map_iff_coeffs_subset (f := algebraMap R k)).mpr fun x hx => ?_
    exact ⟨⟨x, Algebra.subset_adjoin (hp hx)⟩, rfl⟩
  choose f' hf using fun j => down (f j) (by
    intro x hx; simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨j, hx⟩))))
  choose h' hh using fun j => down (h j) (by
    intro x hx; simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact .inl (.inl (.inr ⟨j, hx⟩)))
  choose g' hg using fun i j => down (g i j) (by
    intro x hx; simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact .inl (.inr ⟨i, j, hx⟩))
  choose u' hu using fun i => down (u i) (by
    intro x hx; simp only [s, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact .inr ⟨i, hx⟩)
  let b' : Fin n → R := fun j => ⟨b j, Algebra.subset_adjoin (by simp [s])⟩
  have io : Function.Injective (algebraMap R k) := Subtype.val_injective
  have one' : Missing f' b' h' := Missing.descend (algebraMap R k) io (by
    simp only [hf, hh]; exact one)
  have two' : Separates f' g' u' := Separates.descend (algebraMap R k) io (by
    simp only [hf, hg, hu]; exact two)
  -- reduce modulo a maximal ideal
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R
  have := residue R m
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  exact finiteField (one'.map (Ideal.Quotient.mk m)) (two'.map (Ideal.Quotient.mk m))

end Arche.Lessons.TypesOfModels.AxReduction
