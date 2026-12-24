import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! Over `ℤ[√-5]` the ideal `(2, 1 + √-5)` is indecomposable and not free, but twice it is free of
rank two. So a decomposition into indecomposable modules is not unique. -/

namespace Arche.Lessons.Morita.Decomposition

open Matrix

/-- A module is indecomposable if it is not `0` and not a direct sum of two nonzero submodules. -/
def Indecomposable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M] : Prop :=
  Nontrivial M ∧ ∀ U V : Submodule R M, IsCompl U V → U = ⊥ ∨ V = ⊥

/-- The refuted claim `mod.exact.false-unique-decomposition`. -/
def Claim : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (r s : ℕ) (V : Fin r → Type) (W : Fin s → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] [∀ j, AddCommGroup (W j)]
    [∀ j, Module R (W j)],
    (∀ i, Module.Finite R (V i) ∧ Indecomposable R (V i)) →
    (∀ j, Module.Finite R (W j) ∧ Indecomposable R (W j)) →
    Nonempty ((∀ i, V i) ≃ₗ[R] (∀ j, W j)) →
    r = s ∧ ∃ e : Fin r ≃ Fin s, ∀ i, Nonempty (V i ≃ₗ[R] W (e i))

/-- The ring `ℤ[w]` with `w = √-5`. -/
abbrev Q := ℤ√(-5)

/-- The element `w`. -/
abbrev w : Q := ⟨0, 1⟩

/-- The ideal `(2, 1 + w)`. -/
def I : Ideal Q := Ideal.span {2, 1 + w}

lemma two_mem : (2 : Q) ∈ I := Ideal.subset_span (by simp)
lemma onew_mem : 1 + w ∈ I := Ideal.subset_span (by simp)

/-- `1 - w = 2 - (1 + w)`. -/
lemma onemw_mem : 1 - w ∈ I := by
  have : 1 - w = 2 - (1 + w) := by ring
  rw [this]; exact I.sub_mem two_mem onew_mem

/-! ### The isomorphism -/

/-- `I · I ⊆ 2R`, from the products of the generators. -/
lemma products {x y : Q} (hx : x ∈ I) (hy : y ∈ I) : (2 : Q) ∣ x * y := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hx
  obtain ⟨c, d, rfl⟩ := Ideal.mem_span_pair.1 hy
  have h : (1 + w) * (1 + w) = 2 * (-2 + w) := by decide
  exact ⟨2 * a * c + a * d * (1 + w) + b * c * (1 + w) + b * d * (-2 + w), by
    linear_combination b * d * h⟩

/-- `2M`. -/
def N : Matrix (Fin 2) (Fin 2) Q := !![2, 1 + w; 1 - w, 2]

/-- `M'`. -/
def M' : Matrix (Fin 2) (Fin 2) Q := !![-2, 1 + w; 1 - w, -2]

lemma N_mem (i j : Fin 2) : N i j ∈ I := by
  fin_cases i <;> fin_cases j
  exacts [two_mem, onew_mem, onemw_mem, two_mem]

lemma M'_mem (i j : Fin 2) : M' i j ∈ I := by
  fin_cases i <;> fin_cases j
  exacts [I.neg_mem two_mem, onew_mem, onemw_mem, I.neg_mem two_mem]

/-- `(2M) M' = 2`, that is `M M' = 1`. -/
lemma N_mul_M' : N * M' = (2 : Q) • (1 : Matrix (Fin 2) (Fin 2) Q) := by decide

/-- `M' (2M) = 2`, that is `M' M = 1`. -/
lemma M'_mul_N : M' * N = (2 : Q) • (1 : Matrix (Fin 2) (Fin 2) Q) := by decide

lemma two_cancel {x y : Q} (h : 2 * x = 2 * y) : x = y := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp at h1 h2
  exact Zsqrtd.ext h1 h2

lemma M_exists (v : Fin 2 → I) (i : Fin 2) : ∃ z : Q, (N *ᵥ fun j => (v j : Q)) i = 2 * z := by
  have h : (2 : Q) ∣ ∑ j, N i j * (v j : Q) :=
    Finset.dvd_sum fun j _ => products (N_mem i j) (v j).2
  exact h

/-- The value of `M` on a column in `I ⊕ I`, which is half the value of `2M`. -/
noncomputable def Mval (v : Fin 2 → I) (i : Fin 2) : Q := (M_exists v i).choose

lemma two_Mval (v : Fin 2 → I) : (2 : Q) • Mval v = N *ᵥ fun j => (v j : Q) :=
  funext fun i => (M_exists v i).choose_spec.symm

lemma two_cancel_fun {x y : Fin 2 → Q} (h : (2 : Q) • x = (2 : Q) • y) : x = y :=
  funext fun i => two_cancel (congrFun h i)

lemma M'_mulVec_mem (v : Fin 2 → Q) (i : Fin 2) : (M' *ᵥ v) i ∈ I := by
  have h : ∑ j, M' i j * v j ∈ I := I.sum_mem fun j _ => I.mul_mem_right _ (M'_mem i j)
  exact h

/-- The map `R ⊕ R → I ⊕ I` given by `M'`. -/
def back : (Fin 2 → Q) →ₗ[Q] (Fin 2 → I) where
  toFun v i := ⟨(M' *ᵥ v) i, M'_mulVec_mem v i⟩
  map_add' x y := by ext i : 2; simp [mulVec_add]
  map_smul' a x := by ext i : 2; simp [mulVec_smul]

lemma coe_back (v : Fin 2 → Q) : (fun j => (back v j : Q)) = M' *ᵥ v := rfl

/-- The isomorphism `I ⊕ I ≅ R ⊕ R`: the matrix `M` in one direction and `M'` in the other. -/
noncomputable def iso : (Fin 2 → I) ≃ₗ[Q] (Fin 2 → Q) where
  toFun := Mval
  map_add' x y := two_cancel_fun <| by
    rw [smul_add, two_Mval, two_Mval, two_Mval, ← mulVec_add]; rfl
  map_smul' a x := two_cancel_fun <| by
    rw [smul_comm, two_Mval, RingHom.id_apply, two_Mval, ← mulVec_smul]; rfl
  invFun := back
  left_inv v := by
    ext i : 2
    refine two_cancel ?_
    have h : (2 : Q) • (M' *ᵥ Mval v) = (2 : Q) • fun j => (v j : Q) := by
      rw [← mulVec_smul, two_Mval, mulVec_mulVec, M'_mul_N, smul_mulVec, one_mulVec]
    exact congrFun h i
  right_inv v := two_cancel_fun <| by
    rw [two_Mval, coe_back, mulVec_mulVec, N_mul_M', smul_mulVec, one_mulVec]

/-! ### Both modules are indecomposable -/

/-- The norm shows that `R` is a domain. -/
lemma domain {x y : Q} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  have h1 : x.norm * y.norm = 0 := by rw [← Zsqrtd.norm_mul, h, Zsqrtd.norm_zero]
  simpa [Zsqrtd.norm_eq_zero_iff (by decide : (-5 : ℤ) < 0)] using h1

/-- A nonzero ideal is indecomposable: two nonzero submodules both contain `u u'`. -/
lemma ideal_indecomposable (J : Ideal Q) (hJ : J ≠ ⊥) : Indecomposable Q J := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 hJ, fun U V h => ?_⟩
  by_contra! hc
  obtain ⟨u, hu, hu0⟩ := U.ne_bot_iff.1 hc.1
  obtain ⟨u', hu', hu0'⟩ := V.ne_bot_iff.1 hc.2
  have hU : (u' : Q) • u ∈ U := U.smul_mem _ hu
  have hV : (u : Q) • u' ∈ V := V.smul_mem _ hu'
  have he : (u' : Q) • u = (u : Q) • u' := Subtype.ext (mul_comm _ _)
  have h0 := (Submodule.disjoint_def.1 h.disjoint) _ hU (he ▸ hV)
  rcases domain (congrArg Subtype.val h0 : (u' : Q) * u = 0) with h1 | h1
  · exact hu0' (Subtype.ext h1)
  · exact hu0 (Subtype.ext h1)

lemma indecomposable_congr {R M M₁ : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup M₁] [Module R M₁] (e : M ≃ₗ[R] M₁) (h : Indecomposable R M) :
    Indecomposable R M₁ := by
  refine ⟨have := h.1; e.symm.toEquiv.nontrivial, fun U V hUV => ?_⟩
  exact (h.2 _ _ ((Submodule.orderIsoMapComap e).symm.isCompl hUV)).imp
    (map_eq_bot_iff (Submodule.orderIsoMapComap e).symm).1
    (map_eq_bot_iff (Submodule.orderIsoMapComap e).symm).1

lemma ring_indecomposable : Indecomposable Q Q :=
  indecomposable_congr Submodule.topEquiv (ideal_indecomposable ⊤ top_ne_bot)

lemma I_indecomposable : Indecomposable Q I :=
  ideal_indecomposable I fun h => absurd (h ▸ two_mem) (by rw [Ideal.mem_bot]; decide)

/-! ### They are not isomorphic -/

/-- The homomorphism `x + y w ↦ x + y` to `ℤ/2`. -/
def parity : Q →+* ZMod 2 := Zsqrtd.lift ⟨1, by decide⟩

lemma one_notMem : (1 : Q) ∉ I := by
  intro h
  have : I ≤ RingHom.ker parity := by
    refine Ideal.span_le.2 ?_
    rintro x (rfl | rfl)
    · change parity 2 = 0
      rw [map_ofNat]; rfl
    · change parity _ = 0
      simp [parity, Zsqrtd.lift]; rfl
  have h1 : parity 1 = 0 := this h
  rw [map_one] at h1
  exact absurd h1 (by decide)

lemma not_principal (c : Q) (hc : I = Ideal.span {c}) : False := by
  have h2 : c ∣ 2 := Ideal.mem_span_singleton.1 (hc ▸ two_mem)
  have hw : c ∣ 1 + w := Ideal.mem_span_singleton.1 (hc ▸ onew_mem)
  have hnorm {x : Q} (h : c ∣ x) : c.norm ∣ x.norm := by
    obtain ⟨d, rfl⟩ := h; exact ⟨d.norm, Zsqrtd.norm_mul c d⟩
  have h4 : c.norm ∣ 4 := by simpa [Zsqrtd.norm] using hnorm h2
  have h6 : c.norm ∣ 6 := by simpa [Zsqrtd.norm] using hnorm hw
  have hd : c.norm ∣ 2 := by simpa using dvd_sub h6 h4
  have h0 : 0 ≤ c.norm := Zsqrtd.norm_nonneg (by decide) c
  have hle := Int.le_of_dvd (by decide) hd
  have hn : c.norm = c.re ^ 2 + 5 * c.im ^ 2 := by rw [Zsqrtd.norm_def]; ring
  have hy : c.im = 0 := by nlinarith [sq_nonneg c.re, Int.one_le_abs (z := c.im), sq_abs c.im]
  have hx : c.re = 1 ∨ c.re = -1 := by
    rw [hy] at hn
    have : c.re ≤ 1 := by nlinarith
    have : -1 ≤ c.re := by nlinarith
    have : c.re ≠ 0 := fun h => by rw [hn, h] at hd; norm_num at hd
    omega
  have hcI : c ∈ I := hc ▸ Ideal.mem_span_singleton_self c
  rcases hx with h | h
  · exact one_notMem (by rwa [show c = 1 from Zsqrtd.ext h hy] at hcI)
  · exact one_notMem (by
      rw [show c = -1 from Zsqrtd.ext h (by simpa using hy)] at hcI
      simpa using I.neg_mem hcI)

lemma not_iso : IsEmpty (Q ≃ₗ[Q] I) := by
  refine ⟨fun e => not_principal (e 1) (le_antisymm (fun x hx => ?_) ?_)⟩
  · refine Ideal.mem_span_singleton.2 ⟨e.symm ⟨x, hx⟩, ?_⟩
    have : e (e.symm ⟨x, hx⟩ • (1 : Q)) = ⟨x, hx⟩ := by simp
    rw [map_smul] at this
    simpa [mul_comm] using (congrArg Subtype.val this).symm
  · exact (Ideal.span_singleton_le_iff_mem _).2 (e 1).2

/-! ### The refutation -/

instance : IsNoetherianRing Q := by
  let f : (Fin 2 → ℤ) →ₗ[ℤ] Q :=
    { toFun := fun v => ⟨v 0, v 1⟩
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun a x => by ext <;> simp }
  have : IsNoetherian ℤ Q := isNoetherian_of_surjective f
    (LinearMap.range_eq_top.2 fun x => ⟨![x.re, x.im], by ext <;> simp [f]⟩)
  exact isNoetherian_of_tower ℤ this

/-- `mod.exact.false-unique-decomposition.witness`. The matrices `M = N/2` and `M'` are inverse to
each other and give `I ⊕ I ≅ R ⊕ R`; both `I` and `R` are indecomposable; they are not isomorphic;
so the claim is false. In `R`, which is `End(R)`, the elements `3` and `-2` are not invertible and
their sum is `1`. -/
theorem witness :
    (N * M' = (2 : Q) • 1 ∧ M' * N = (2 : Q) • 1 ∧
      ∃ e : (Fin 2 → I) ≃ₗ[Q] (Fin 2 → Q),
        (∀ v, (2 : Q) • e v = N *ᵥ fun j => (v j : Q)) ∧
        ∀ v, (fun j => (e.symm v j : Q)) = M' *ᵥ v) ∧
    (Indecomposable Q Q ∧ Indecomposable Q I) ∧
    IsEmpty (Q ≃ₗ[Q] I) ∧
    ¬ Claim ∧
    (Nonempty (Module.End Q Q ≃+* Q) ∧ ¬ IsUnit (3 : Q) ∧ ¬ IsUnit (-2 : Q) ∧ (3 : Q) + -2 = 1) := by
  refine ⟨⟨N_mul_M', M'_mul_N, iso, two_Mval, coe_back⟩, ⟨ring_indecomposable, I_indecomposable⟩,
    not_iso, fun h => ?_, ⟨⟨(RingEquiv.moduleEndSelf Q).symm.trans (RingEquiv.toOpposite Q).symm⟩, ?_, ?_, by decide⟩⟩
  · obtain ⟨-, e, he⟩ := h Q 2 2 (fun _ => Q) (fun _ => I)
      (fun _ => ⟨inferInstance, ring_indecomposable⟩) (fun _ => ⟨inferInstance, I_indecomposable⟩)
      ⟨iso.symm⟩
    exact not_iso.false (he 0).some
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide)]; decide
  · rw [← Zsqrtd.norm_eq_one_iff' (by decide)]; decide

end Arche.Lessons.Morita.Decomposition
