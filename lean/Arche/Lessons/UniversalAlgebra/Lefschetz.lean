import Arche.Lessons.LieRepresentations.Reducible

/-! # Adding a point and removing a point

The space with the subsets of `{1,…,n}` as a basis is `Finset (Fin n) →₀ ℂ`. -/

namespace Arche.Lessons.UniversalAlgebra.Lefschetz
open Module LieRepresentations LieRepresentations.Sl2Model
open scoped DirectSum
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-- The complex vector space with the subsets as a basis. -/
abbrev V (n : ℕ) := Finset (Fin n) →₀ ℂ

variable {n : ℕ}

/-- The basis vector of a subset. -/
abbrev bas (S : Finset (Fin n)) : V n := Finsupp.single S 1

/-- `e S = ∑ S ∪ {x}` over `x ∉ S`. -/
def E (n : ℕ) : End ℂ (V n) := Finsupp.linearCombination ℂ fun S => ∑ x ∈ Sᶜ, bas (insert x S)
/-- `f S = ∑ S \ {x}` over `x ∈ S`. -/
def F (n : ℕ) : End ℂ (V n) := Finsupp.linearCombination ℂ fun S => ∑ x ∈ S, bas (S.erase x)
/-- `h S = (2|S| - n) S`. -/
def H (n : ℕ) : End ℂ (V n) := Finsupp.linearCombination ℂ fun S => (2 * (S.card : ℂ) - n) • bas S

lemma E_bas (S : Finset (Fin n)) : E n (bas S) = ∑ x ∈ Sᶜ, bas (insert x S) := by simp [E]
lemma F_bas (S : Finset (Fin n)) : F n (bas S) = ∑ x ∈ S, bas (S.erase x) := by simp [F]
lemma H_bas (S : Finset (Fin n)) : H n (bas S) = (2 * (S.card : ℂ) - n) • bas S := by
  simp only [H, Finsupp.linearCombination_single, one_smul]

lemma ext_bas {f g : End ℂ (V n)} (h : ∀ S, f (bas S) = g (bas S)) : f = g :=
  Finsupp.lhom_ext' fun S => LinearMap.ext_ring (h S)

/-! ## Step 1 -/

/-- `e` raises the number of elements by one. -/
lemma he_rel : H n * E n - E n * H n = (2 : ℂ) • E n := by
  apply ext_bas
  intro S
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, H_bas, map_smul, E_bas,
    map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hx), ← sub_smul]
  congr 1
  push_cast
  ring

/-- `f` lowers it by one. -/
lemma hf_rel : H n * F n - F n * H n = (-2 : ℂ) • F n := by
  apply ext_bas
  intro S
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, H_bas, map_smul, F_bas,
    map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have c := Finset.card_erase_add_one hx
  rw [← c, ← sub_smul]
  congr 1
  push_cast
  ring

/-- The sets `(S \ {x}) ∪ {y}` with `x ∈ S` and `y ∉ S`. -/
def exchanged (S : Finset (Fin n)) : V n := ∑ x ∈ S, ∑ y ∈ Sᶜ, bas (insert y (S.erase x))

/-- In `efS` the choice `y = x` gives `S`, which occurs `|S|` times. -/
lemma EF_bas (S : Finset (Fin n)) : E n (F n (bas S)) = (S.card : ℂ) • bas S + exchanged S := by
  rw [F_bas, map_sum, exchanged, Nat.cast_smul_eq_nsmul, ← Finset.sum_const, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [E_bas, show (S.erase x)ᶜ = insert x Sᶜ by ext y; simp,
    Finset.sum_insert (by simpa using hx), Finset.insert_erase hx]

/-- In `feS` one gets `S` exactly `n - |S|` times, and the same exchanged sets. -/
lemma FE_bas (S : Finset (Fin n)) :
    F n (E n (bas S)) = ((n : ℂ) - S.card) • bas S + exchanged S := by
  have c : ((n : ℂ) - S.card) = (Sᶜ.card : ℂ) := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (by simpa using S.card_le_univ)]
  rw [c, E_bas, map_sum, exchanged, Finset.sum_comm, Nat.cast_smul_eq_nsmul, ← Finset.sum_const,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hy : y ∉ S := Finset.mem_compl.mp hy
  rw [F_bas, Finset.sum_insert hy, Finset.erase_insert hy]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.erase_insert_of_ne]
  rintro rfl
  exact hy hx

lemma ef_rel : E n * F n - F n * E n = H n := by
  apply ext_bas
  intro S
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, EF_bas, FE_bas, H_bas]
  module

lemma he_apply (x : V n) : H n (E n x) = E n (H n x) + (2 : ℂ) • E n x := by
  have := LinearMap.congr_fun he_rel x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at this
  rw [← this]; abel
lemma hf_apply (x : V n) : H n (F n x) = F n (H n x) + (-2 : ℂ) • F n x := by
  have := LinearMap.congr_fun hf_rel x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at this
  rw [← this]; abel
lemma ef_apply (x : V n) : E n (F n x) = F n (E n x) + H n x := by
  have := LinearMap.congr_fun ef_rel x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at this
  rw [← this]; abel

/-- `V` is a representation of `sl₂(ℂ)`. -/
def rep (n : ℕ) : L →ₗ⁅ℂ⁆ End ℂ (V n) := act (H n) (E n) (F n) he_apply hf_apply ef_apply

/-! ## Step 2 -/
section Ladders
variable {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule L W] [LieModule ℂ L W]
  [FiniteDimensional ℂ W]

/-- The splitting into ladders of `ring.lie.sl2-reducible`, as a basis `v_{i,j}`, `0 ≤ j ≤ m_i`. -/
lemma ladders : ∃ (ι : Type) (_ : Fintype ι) (m : ι → ℕ) (b : Basis (Σ i, Fin (m i + 1)) ℂ W),
    (∀ p, ⁅h, b p⁆ = ((m p.1 : ℂ) - 2 * p.2.val) • b p) ∧
    ∀ i j (hj : j < m i), ⁅e, b ⟨i, ⟨j + 1, by omega⟩⟩⁆ =
      ((j + 1 : ℂ) * (m i - j)) • b ⟨i, ⟨j, by omega⟩⟩ := by
  obtain ⟨ι, _, _, m, ⟨T⟩⟩ := Reducible.ladder_sum (V := W)
  let b : Basis (Σ i, Fin (m i + 1)) ℂ W :=
    (DFinsupp.basis fun i => ladBasis (m i)).map T.toLinearEquiv
  let J (i : ι) : Lad (m i) →ₗ⁅ℂ,L⁆ W :=
    T.toLieModuleHom.comp (DirectSum.lieModuleOf ℂ ι L (fun i => Lad (m i)) i)
  have q (p) : b p = J p.1 (vec (m p.1) p.2.val) := by
    change T ((DFinsupp.basis fun i => ladBasis (m i)) p) = _
    rw [Reducible.sumBasis, basis_vec]
    rfl
  refine ⟨ι, inferInstance, m, b, fun p => ?_, fun i j hj => ?_⟩
  · rw [q, ← LieModuleHom.map_lie, h_vec, map_smul]
  · rw [q, q, ← LieModuleHom.map_lie, e_vec, map_smul]

/-- Step 2. `e^m` maps the eigenspace of `h` for `-m` bijectively to that for `m`. -/
lemma power_bijective (r : ℕ) :
    Set.BijOn (fun x => (LieModule.toEnd ℂ L W e ^ r) x)
      ((LieModule.toEnd ℂ L W h).eigenspace (-(r : ℂ))) ((LieModule.toEnd ℂ L W h).eigenspace (r : ℂ)) := by
  obtain ⟨ι, _, m, b, hb, eb⟩ := ladders (W := W)
  set A := LieModule.toEnd ℂ L W e
  set D := LieModule.toEnd ℂ L W h
  have hD (p) : D (b p) = ((m p.1 : ℂ) - 2 * p.2.val) • b p := hb p
  -- applying `e` successively leads to a multiple different from `0`
  have climb (i : ι) (j : ℕ) : ∀ s (hs : j + s ≤ m i),
      ∃ c : ℂ, c ≠ 0 ∧ (A ^ s) (b ⟨i, ⟨j + s, by omega⟩⟩) = c • b ⟨i, ⟨j, by omega⟩⟩ := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨1, one_ne_zero, by simp⟩
    | succ s ih =>
      intro hs
      obtain ⟨c, nc, hc⟩ := ih (by omega)
      refine ⟨((j + s : ℕ) + 1 : ℂ) * (m i - (j + s : ℕ)) * c, mul_ne_zero ?_ nc, ?_⟩
      · refine mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (j + s)) (sub_ne_zero.mpr ?_)
        exact_mod_cast (by omega : m i ≠ j + s)
      · have t : A (b ⟨i, ⟨j + (s + 1), by omega⟩⟩) =
            (((j + s : ℕ) + 1 : ℂ) * (m i - (j + s : ℕ))) • b ⟨i, ⟨j + s, by omega⟩⟩ :=
          eb i (j + s) (by omega)
        rw [pow_succ, mul_apply_eq_comp, t, map_smul, hc, smul_smul]
  -- `e` raises the eigenvalue by `2`
  have raise (s : ℕ) : ∀ (c : ℂ) (x : W), D x = c • x → D ((A ^ s) x) = (c + 2 * s) • (A ^ s) x := by
    induction s with
    | zero => intro c x hx; simpa using hx
    | succ s ih =>
      intro c x hx
      have one : D (A x) = (c + 2) • A x := by
        have t : D (A x) = A (D x) + (2 : ℂ) • A x := relHE x
        rw [t, hx, map_smul, add_smul]
      rw [pow_succ, mul_apply_eq_comp, ih _ _ one]
      congr 1
      push_cast
      ring
  have maps : ∀ x ∈ D.eigenspace (-(r : ℂ)), (A ^ r) x ∈ D.eigenspace (r : ℂ) := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [raise r _ _ hx]
    congr 1
    ring
  let T : D.eigenspace (-(r : ℂ)) →ₗ[ℂ] D.eigenspace (r : ℂ) := (A ^ r).restrict maps
  -- the eigenspace for `r` is spanned by the `v_{i,j}` with `m_i = 2j + r`, and these are reached
  have coord (x : W) (p) : b.repr (D x) p = ((m p.1 : ℂ) - 2 * p.2.val) * b.repr x p := by
    suffices b.coord p ∘ₗ D = ((m p.1 : ℂ) - 2 * p.2.val) • b.coord p from LinearMap.congr_fun this x
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply, hD, map_smul, LinearMap.smul_apply, Basis.coord_apply]
    by_cases q : j = p
    · subst j; rfl
    · simp [q]
  have sur : Function.Surjective T := by
    rintro ⟨y, hy⟩
    suffices y ∈ (D.eigenspace (-(r : ℂ))).map (A ^ r) by
      obtain ⟨x, hx, rfl⟩ := this
      exact ⟨⟨x, hx⟩, rfl⟩
    rw [← b.sum_repr y]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases z : b.repr y p = 0
    · rw [z, zero_smul]; exact Submodule.zero_mem _
    refine Submodule.smul_mem _ _ ?_
    have w : (m p.1 : ℂ) - 2 * p.2.val = r := by
      have t := coord y p
      rw [Module.End.mem_eigenspace_iff.mp hy, map_smul, smul_apply, smul_eq_mul] at t
      exact (mul_right_cancel₀ z t).symm
    have w' : m p.1 = r + 2 * p.2.val := by
      rw [sub_eq_iff_eq_add] at w; exact_mod_cast w
    obtain ⟨i, ⟨j, hj⟩⟩ := p
    simp only at w'
    obtain ⟨c, nc, hc⟩ := climb i j r (by omega)
    refine ⟨c⁻¹ • b ⟨i, ⟨j + r, by omega⟩⟩, ?_, ?_⟩
    · refine Submodule.smul_mem _ _ (Module.End.mem_eigenspace_iff.mpr ?_)
      rw [hD]
      congr 1
      simp only [w']
      push_cast
      ring
    · rw [map_smul, hc, smul_smul, inv_mul_cancel₀ nc, one_smul]
  -- in each ladder both eigenvalues occur equally often
  have dims : finrank ℂ (D.eigenspace (-(r : ℂ))) = finrank ℂ (D.eigenspace (r : ℂ)) := by
    rw [Reducible.diagonal b D _ hD, Reducible.diagonal b D _ hD]
    refine Nat.card_congr ((Equiv.sigmaCongrRight fun i => Fin.revPerm).subtypeEquiv fun p => ?_)
    obtain ⟨i, j⟩ := p
    have : ((Fin.rev j).val : ℂ) = m i - j.val := by
      rw [Fin.val_rev, show m i + 1 - (j.val + 1) = m i - j.val by omega, Nat.cast_sub (by omega)]
    change (m i : ℂ) - 2 * j.val = -r ↔ (m i : ℂ) - 2 * (Fin.rev j).val = r
    rw [this]
    constructor <;> intro t <;> linear_combination -t
  have inj : Function.Injective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur
  refine ⟨maps, fun x hx y hy q => ?_, fun y hy => ?_⟩
  · exact congrArg Subtype.val (inj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext q))
  · obtain ⟨x, hx⟩ := sur ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
end Ladders

/-! ## Step 3 -/

/-- The span of the subsets with `k` elements. -/
def level (n k : ℕ) : Submodule ℂ (V n) := Submodule.span ℂ (bas '' {S | S.card = k})

/-- `V_k` is the eigenspace of `h` for `2k - n`. -/
lemma level_eq (k : ℕ) : level n k = (H n).eigenspace (2 * (k : ℂ) - n) := by
  apply le_antisymm
  · rw [level, Submodule.span_le]
    rintro _ ⟨S, rfl, rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr (H_bas S)
  · intro x hx
    have coord (x : V n) (S) : (H n x) S = (2 * (S.card : ℂ) - n) * x S := by
      suffices FunLike.evalLinearMap ℂ (V n) S ∘ₗ H n = (2 * (S.card : ℂ) - n) • FunLike.evalLinearMap ℂ (V n) S from
        LinearMap.congr_fun this x
      refine Finsupp.lhom_ext' fun T => LinearMap.ext_ring ?_
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, H_bas, LinearMap.smul_apply,
        FunLike.evalLinearMap_apply, smul_apply]
      by_cases q : T = S
      · rw [q]
      · simp [q]
    rw [← x.sum_single]
    refine Submodule.sum_mem _ fun S hS => ?_
    have t := coord x S
    rw [Module.End.mem_eigenspace_iff.mp hx, smul_apply, smul_eq_mul] at t
    have t := mul_right_cancel₀ (Finsupp.mem_support_iff.mp hS) t
    have c : S.card = k := by
      have : (S.card : ℂ) = k := by linear_combination -t / 2
      exact_mod_cast this
    rw [show Finsupp.single S (x S) = x S • bas S by simp]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, c, rfl⟩)

/-- Part (b): Step 2 for `m = n - 2k`. -/
lemma power_level (k : ℕ) (hk : 2 * k ≤ n) :
    Set.BijOn (fun x => (E n ^ (n - 2 * k)) x) (level n k) (level n (n - k)) := by
  let _ : LieRingModule L (V n) := LieRingModule.compLieHom (V n) (rep n)
  let _ : LieModule ℂ L (V n) := LieModule.compLieHom (V n) (rep n)
  have te : LieModule.toEnd ℂ L (V n) e = E n := act_e _ _ _ he_apply hf_apply ef_apply
  have th : LieModule.toEnd ℂ L (V n) h = H n := act_h _ _ _ he_apply hf_apply ef_apply
  have t := power_bijective (W := V n) (n - 2 * k)
  rw [te, th] at t
  rw [level_eq, level_eq]
  convert t using 3
  · rw [Nat.cast_sub hk]; push_cast; ring
  · rw [Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub hk]; push_cast; ring

lemma E_maps (k : ℕ) : Set.MapsTo (E n) (level n k) (level n (k + 1)) := by
  intro x hx
  rw [level_eq] at hx
  rw [level_eq]
  have := Module.End.mem_eigenspace_iff.mp hx
  refine Module.End.mem_eigenspace_iff.mpr ?_
  rw [he_apply, this, map_smul, ← add_smul]
  congr 1
  push_cast
  ring

lemma E_pow_maps (s k : ℕ) : Set.MapsTo (fun x => (E n ^ s) x) (level n k) (level n (k + s)) := by
  induction s with
  | zero => intro x hx; simpa using hx
  | succ s ih =>
    intro x hx
    simp only [pow_succ', mul_apply_eq_comp]
    exact E_maps _ (ih hx)

/-- Part (c): the first factor of an injective map is injective, the last factor of a surjective
map is surjective. -/
lemma injective_below (k : ℕ) (hk : 2 * k < n) : Set.InjOn (E n) (level n k) := by
  intro x hx y hy q
  refine (power_level k hk.le).injOn hx hy ?_
  obtain ⟨s, hs⟩ : ∃ s, n - 2 * k = s + 1 := ⟨n - 2 * k - 1, by omega⟩
  simp only [hs, pow_succ, mul_apply_eq_comp, q]

lemma surjective_above (k : ℕ) (hk : n - 1 ≤ 2 * k) (hn : k < n) :
    Set.SurjOn (E n) (level n k) (level n (k + 1)) := by
  -- `l = n - k - 1`
  obtain ⟨l, hl⟩ : ∃ l, n = k + 1 + l := ⟨n - k - 1, by omega⟩
  have b := (power_level (n := n) l (by omega)).surjOn
  rw [show n - l = k + 1 by omega] at b
  intro y hy
  obtain ⟨x, hx, rfl⟩ := b hy
  obtain ⟨s, hs⟩ : ∃ s, n - 2 * l = s + 1 := ⟨n - 2 * l - 1, by omega⟩
  refine ⟨(E n ^ s) x, ?_, by simp only [hs, pow_succ', mul_apply_eq_comp]⟩
  have := E_pow_maps s l hx
  rwa [show l + s = k by omega] at this

/-- `comb.order.lefschetz.proof`. (a) The three relations, and `V` as a representation of `sl₂(ℂ)`
on which `h`, `e`, `f` act by the three operators; (b) `e^{n-2k} : V_k → V_{n-k}` is bijective for
`k ≤ n/2`; (c) `e : V_k → V_{k+1}` is injective if `2k < n`, and surjective if `2k ≥ n - 1` and
`k < n`. -/
theorem lefschetz (n : ℕ) :
    (⁅H n, E n⁆ = (2 : ℂ) • E n ∧ ⁅H n, F n⁆ = (-2 : ℂ) • F n ∧ ⁅E n, F n⁆ = H n ∧
      ∃ ρ : L →ₗ⁅ℂ⁆ End ℂ (V n), ρ h = H n ∧ ρ e = E n ∧ ρ f = F n) ∧
    (∀ k : ℕ, 2 * k ≤ n → Set.BijOn (fun x => (E n ^ (n - 2 * k)) x) (level n k) (level n (n - k))) ∧
    (∀ k : ℕ, 2 * k < n → Set.MapsTo (E n) (level n k) (level n (k + 1)) ∧
      Set.InjOn (E n) (level n k)) ∧
    ∀ k : ℕ, (n : ℤ) - 1 ≤ 2 * k → k < n → Set.MapsTo (E n) (level n k) (level n (k + 1)) ∧
      Set.SurjOn (E n) (level n k) (level n (k + 1)) :=
  ⟨⟨he_rel, hf_rel, ef_rel, rep n, act_h _ _ _ _ _ _, act_e _ _ _ _ _ _, act_f _ _ _ _ _ _⟩,
    power_level, fun k hk => ⟨E_maps k, injective_below k hk⟩,
    fun k hk hn => ⟨E_maps k, surjective_above k (by omega) hn⟩⟩

end
end Arche.Lessons.UniversalAlgebra.Lefschetz
