import Arche.Lessons.CertFour.LinBasics.Shared

namespace Arche.Lessons.CertFour.LinBasics.RegularAction

open Matrix Module Shared

variable {F : Type*} [Field F] {n k : ℕ}

/-- The matrix with columns `v₁, …, v_n`. -/
def columns (v : Fin n → Fin n → F) : Matrix (Fin n) (Fin n) F := (of v)ᵀ

/-- Column `j` of a matrix `g` is `g e_j`. -/
theorem mulVec_e (g : Matrix (Fin n) (Fin n) F) (j : Fin n) : g *ᵥ Pi.single j 1 = g.col j :=
  mulVec_single_one g j

/-- The standard basis. -/
def standard (F : Type*) [Field F] (n : ℕ) : Frames F n :=
  have h : LinearIndependent F (fun j : Fin n => (Pi.single j 1 : Fin n → F)) := by
    convert (Pi.basisFun F (Fin n)).linearIndependent with j
    exact (Pi.basisFun_apply F (Fin n) j).symm
  ⟨fun j => Pi.single j 1, h, spans h⟩

/-- `M_𝓑`: the matrix with the vectors of an ordered basis as columns; it is invertible. -/
noncomputable def M (b : Frames F n) : GL (Fin n) F :=
  have h : IsUnit (columns b.1) := linearIndependent_col_iff_isUnit.mp b.2.1
  h.unit

theorem M_val (b : Frames F n) : (M b).val = columns b.1 := rfl

theorem M_e (b : Frames F n) : M b • standard F n = b :=
  Subtype.ext (funext fun j => mulVec_e (columns b.1) j)

/-- A matrix is determined by the images of `e₁, …, e_n`. -/
theorem determined {g h : GL (Fin n) F} (eq : g • standard F n = h • standard F n) : g = h := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := congrFun (congrArg Subtype.val eq) j
  rw [frame_smul, frame_smul] at this
  change g.val *ᵥ Pi.single j 1 = h.val *ᵥ Pi.single j 1 at this
  rw [mulVec_e, mulVec_e] at this
  exact congrFun this i

/-- `h` carries `𝓑` to `𝓑'` exactly when `h = M_𝓑' M_𝓑⁻¹`. -/
theorem carries_iff (b c : Frames F n) (h : GL (Fin n) F) : h • b = c ↔ h = M c * (M b)⁻¹ := by
  calc h • b = c ↔ (h * M b) • standard F n = M c • standard F n := by rw [mul_smul, M_e, M_e]
    _ ↔ h * M b = M c := ⟨determined, fun e => by rw [e]⟩
    _ ↔ h = M c * (M b)⁻¹ := eq_mul_inv_iff_mul_eq.symm

theorem simply_transitive (b c : Frames F n) : ∃! g : GL (Fin n) F, g • b = c :=
  ⟨M c * (M b)⁻¹, (carries_iff b c _).mpr rfl, fun h e => (carries_iff b c h).mp e⟩

theorem columns_bijective : Function.Bijective fun g : GL (Fin n) F => g • standard F n :=
  ⟨fun _ _ => determined, fun b => ⟨M b, M_e b⟩⟩

/-- An independent `k`-tuple is the beginning of an ordered basis. -/
theorem extends_to_basis (hk : k ≤ n) (v : Tuples F n k) :
    ∃ b : Frames F n, ∀ j : Fin k, b.1 (Fin.castLE hk j) = v.1 j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  let B := Basis.sumExtend v.2
  have := Module.Finite.finite_basis B
  have : Finite (Basis.sumExtendIndex v.2) :=
    Finite.of_injective (Sum.inr : _ → Fin k ⊕ _) Sum.inr_injective
  have := Fintype.ofFinite (Basis.sumExtendIndex v.2)
  have card : Fintype.card (Basis.sumExtendIndex v.2) = m := by
    have h := finrank_eq_nat_card_basis B
    rw [finrank_fin_fun, Nat.card_sum, Nat.card_fin, Nat.card_eq_fintype_card] at h
    omega
  let e := Fintype.equivFinOfCardEq card
  let s : Fin (k + m) ≃ Fin k ⊕ Basis.sumExtendIndex v.2 :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) e.symm)
  have ind : LinearIndependent F (fun i => B (s i)) := B.linearIndependent.comp s s.injective
  refine ⟨⟨fun i => B (s i), ind, spans ind⟩, fun j => ?_⟩
  have : s (Fin.castLE hk j) = Sum.inl j := by
    change Equiv.sumCongr _ _ (finSumFinEquiv.symm (Fin.castAdd m j)) = _
    rw [finSumFinEquiv_symm_apply_castAdd]
    rfl
  change B (s _) = _
  rw [this]
  simp only [B, Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
  rfl

theorem tuples_transitive (hk : k ≤ n) (v w : Tuples F n k) : ∃ g : GL (Fin n) F, g • v = w := by
  obtain ⟨b, hb⟩ := extends_to_basis hk v
  obtain ⟨c, hc⟩ := extends_to_basis hk w
  obtain ⟨g, hg, _⟩ := simply_transitive b c
  refine ⟨g, Subtype.ext (funext fun j => ?_)⟩
  rw [tuple_smul, ← hb, ← frame_smul, hg, hc]

/-- A basis of a `k`-dimensional subspace, as an independent `k`-tuple that spans it. -/
theorem basis_of (W : Subspaces F n k) :
    ∃ w : Tuples F n k, Submodule.span F (Set.range w.1) = W.1 := by
  let b := finBasisOfFinrankEq F W.1 W.2
  refine ⟨⟨fun j => (b j).val, b.linearIndependent.map' W.1.subtype W.1.ker_subtype⟩, ?_⟩
  have : Set.range (fun j => (b j).val) = W.1.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  dsimp only
  rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

theorem subspaces_transitive (hk : k ≤ n) (W W' : Subspaces F n k) :
    ∃ g : GL (Fin n) F, g • W = W' := by
  obtain ⟨w, hw⟩ := basis_of W
  obtain ⟨w', hw'⟩ := basis_of W'
  obtain ⟨g, hg⟩ := tuples_transitive hk w w'
  refine ⟨g, Subtype.ext ?_⟩
  rw [subspace_smul, ← hw, ← hw', Submodule.map_span, ← hg, ← Set.range_comp]
  rfl

theorem tuples_nonempty (F : Type*) [Field F] (hk : k ≤ n) : Nonempty (Tuples F n k) :=
  ⟨⟨fun j => (standard F n).1 (Fin.castLE hk j),
    (standard F n).2.1.comp _ (Fin.castLE_injective hk)⟩⟩

/-- grp.linear.regular-action-on-bases.proof-matrix-with-given-columns.

The three rules `g·(v_j) = (g v_j)` on ordered bases, on independent `k`-tuples, and `g·W = gW` on
`k`-dimensional subspaces are actions of `GL_n(F)` (the instances of `Shared`, whose rules are
repeated here). The first is simply transitive and `g ↦` (columns of `g`) is a bijection onto the
ordered bases; the other two are transitive on non-empty sets for `k ≤ n`. -/
theorem regular (F : Type*) [Field F] (n : ℕ) :
    ((∀ (g : GL (Fin n) F) (b : Frames F n) (j : Fin n), (g • b).1 j = g.val *ᵥ b.1 j) ∧
      (∀ (g h : GL (Fin n) F) (b : Frames F n),
        (1 : GL (Fin n) F) • b = b ∧ (g * h) • b = g • h • b) ∧
      (∀ b c : Frames F n, ∃! g : GL (Fin n) F, g • b = c) ∧
      ∃ f : GL (Fin n) F → Frames F n, Function.Bijective f ∧
        ∀ g j, (f g).1 j = g.val.col j ∧ (f g).1 j = g.val *ᵥ Pi.single j 1) ∧
    (∀ k, k ≤ n →
      (∀ (g : GL (Fin n) F) (v : Tuples F n k) (j : Fin k), (g • v).1 j = g.val *ᵥ v.1 j) ∧
      (∀ (g h : GL (Fin n) F) (v : Tuples F n k),
        (1 : GL (Fin n) F) • v = v ∧ (g * h) • v = g • h • v) ∧
      Nonempty (Tuples F n k) ∧ ∀ v w : Tuples F n k, ∃ g : GL (Fin n) F, g • v = w) ∧
    ∀ k, k ≤ n →
      (∀ (g : GL (Fin n) F) (W : Subspaces F n k),
        ((g • W).1 : Set (Fin n → F)) = (fun w => g.val *ᵥ w) '' W.1) ∧
      (∀ (g h : GL (Fin n) F) (W : Subspaces F n k),
        (1 : GL (Fin n) F) • W = W ∧ (g * h) • W = g • h • W) ∧
      Nonempty (Subspaces F n k) ∧ ∀ W W' : Subspaces F n k, ∃ g : GL (Fin n) F, g • W = W' := by
  refine ⟨⟨fun _ _ _ => rfl, fun g h b => ⟨one_smul _ b, mul_smul g h b⟩, simply_transitive,
    fun g => g • standard F n, columns_bijective, fun g j => ⟨mulVec_e g.val j, rfl⟩⟩, ?_, ?_⟩
  · intro k hk
    exact ⟨fun _ _ _ => rfl, fun g h v => ⟨one_smul _ v, mul_smul g h v⟩, tuples_nonempty F hk,
      tuples_transitive hk⟩
  · intro k hk
    obtain ⟨v⟩ := tuples_nonempty F hk
    exact ⟨fun _ _ => rfl, fun g h v => ⟨one_smul _ v, mul_smul g h v⟩,
      ⟨⟨Submodule.span F (Set.range v.1), (finrank_span_eq_card v.2).trans (Fintype.card_fin k)⟩⟩,
      subspaces_transitive hk⟩

end Arche.Lessons.CertFour.LinBasics.RegularAction
