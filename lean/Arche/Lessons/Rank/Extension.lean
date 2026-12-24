import Mathlib

namespace Arche.Lessons.Rank.Extension
open Matrix Module Submodule
variable {K L : Type*} [Field K] [Field L] {m n : ℕ}

-- Keep a column exactly when it adds a new direction to the preceding columns.
private def piv (A : Matrix (Fin m) (Fin n) K) : Set (Fin n) :=
  {j | A.col j ∉ span K (A.col '' Set.Iio j)}

private theorem independent (A : Matrix (Fin m) (Fin n) K) :
    LinearIndepOn K A.col (piv A) := by
  classical
  suffices ∀ s : Finset (Fin n), ↑s ⊆ piv A → LinearIndepOn K A.col (s : Set _) by
    simpa using this (piv A).toFinset
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s lt ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff]
    rintro ⟨ha,hs⟩
    refine (linearIndepOn_insert (fun h => (lt a h).false)).mpr ⟨ih hs, ?_⟩
    exact fun h => ha (span_mono (Set.image_mono (show (s : Set _) ⊆ Set.Iio a from
      fun x hx => lt x hx)) h)

-- The first basis vectors are the pivot columns in their original order.
private theorem adapted (A : Matrix (Fin m) (Fin n) K) :
    ∃ (b : Basis (Fin m) K (Fin m → K)) (t : piv A → Fin m),
      StrictMono t ∧ (∀ x, b (t x) = A.col x.val) ∧
      (∀ i j, b.equivFun (A.col j) i ≠ 0 → ∃ x, t x = i ∧ x.val ≤ j) ∧
      (∀ x i, i < t x → ∃ y, t y = i) := by
  classical
  let v : piv A → Fin m → K := fun x => A.col x.val
  have li : LinearIndependent K v := independent A
  let b₀ := Basis.sumExtend li
  let e := b₀.indexEquiv (Pi.basisFun K (Fin m))
  let f : piv A → Fin m := fun x => e (.inl x)
  have inj : Function.Injective f := e.injective.comp Sum.inl_injective
  have size := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at size
  let o := (Fintype.orderIsoFinOfCardEq (piv A) rfl).symm
  let t := fun x => Fin.castLE size (o x)
  have mono : StrictMono t := fun _ _ h => o.strictMono h
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair f t inj mono.injective
  let b := b₀.reindex (e.trans σ)
  have hit (x : piv A) : b (t x) = A.col x.val := by
    rw [← hσ, Basis.reindex_apply]
    change b₀ ((e.trans σ).symm ((e.trans σ) (.inl x))) = _
    rw [Equiv.symm_apply_apply]
    simp only [b₀, Basis.sumExtend, Basis.reindex_apply, Basis.coe_extend]
    rfl
  refine ⟨b,t,mono,hit,?_,?_⟩
  · intro i j
    refine (wellFounded_lt : WellFounded ((· < ·) : Fin n → Fin n → Prop)).induction
      (C := fun j => b.equivFun (A.col j) i ≠ 0 → ∃ x, t x = i ∧ x.val ≤ j) j ?_
    intro j ih
    ·
      intro nz
      by_cases hj : j ∈ piv A
      · let x : piv A := ⟨j,hj⟩
        change b.equivFun (A.col x.val) i ≠ 0 at nz
        rw [← hit x, b.equivFun_self] at nz
        exact ⟨x, by_contra fun h => nz (ite_eq_right h), le_rfl⟩
      · have dep : A.col j ∈ span K (A.col '' Set.Iio j) := not_not.mp hj
        by_contra no
        apply nz
        generalize A.col j = w at dep ⊢
        induction dep using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨k,hk,rfl⟩ := hw
          by_contra ne
          obtain ⟨x,hx,hk'⟩ := ih k hk ne
          exact no ⟨x,hx,hk'.trans (le_of_lt hk)⟩
        | zero => simp
        | add x y _ _ hx hy => rw [_root_.map_add, Pi.add_apply, hx, hy, zero_add]
        | smul a x _ hx => rw [map_smul, Pi.smul_apply, hx, smul_zero]
  · intro x i hi
    let j : Fin (Fintype.card (piv A)) := ⟨i.val, lt_trans hi (o x).isLt⟩
    exact ⟨o.symm j, by simp [t,j]⟩

private theorem reduce (A : Matrix (Fin m) (Fin n) K) :
    ∃ (P : Matrix (Fin m) (Fin m) K) (l : Fin m → WithTop (Fin n)),
      IsUnit P ∧ (P*A).IsReducedRowEchelon ∧ (P*A).IsPivotedBy l := by
  classical
  obtain ⟨b,t,mono,hit,support,initial⟩ := adapted A
  let P := Matrix.toLin'.symm b.equivFun.toLinearMap
  have act (v : Fin m → K) : P *ᵥ v = b.equivFun v := by
    rw [← Matrix.toLin'_apply, show Matrix.toLin' P = _ from
      Matrix.toLin'.apply_symm_apply b.equivFun.toLinearMap]
    rfl
  have unit : IsUnit P := Matrix.mulVec_injective_iff_isUnit.mp (by
    intro x y h
    rw [act,act] at h
    exact b.equivFun.injective h)
  let R := P*A
  have entry (i j) : R i j = b.equivFun (A.col j) i := congrFun (act (A.col j)) i
  have single (x : piv A) (i) : R i x.val = if t x = i then 1 else 0 := by
    rw [entry, ← hit, b.equivFun_self]
  have first (x : piv A) : R.IsLeadingEntry (t x) x.val := by
    refine ⟨?_, by simp [single]⟩
    intro j hj
    rw [entry]
    by_contra ne
    obtain ⟨y,hy,h⟩ := support _ _ ne
    exact hj.not_ge (mono.injective hy ▸ h)
  have echelon : R.IsRowEchelon := by
    intro i k hik j zero
    rw [entry]
    by_contra ne
    obtain ⟨x,rfl,hx⟩ := support _ _ ne
    obtain ⟨y,rfl⟩ := initial x i hik
    exact (first y).2 (zero _ (lt_of_lt_of_le (mono.lt_iff_lt.mp hik) hx))
  have lead {i j} (h : R.IsLeadingEntry i j) : ∃ x, t x = i ∧ x.val = j := by
    obtain ⟨x,rfl,_⟩ := support i j (by rw [← entry]; exact h.2)
    exact ⟨x,rfl,(first x).unique h⟩
  let l : Fin m → WithTop (Fin n) := fun i =>
    if h : ∃ x, t x = i then ↑h.choose.val else ⊤
  refine ⟨P,l,unit,⟨echelon,?_,?_⟩,⟨echelon,?_⟩⟩
  · intro i j h
    obtain ⟨x,rfl,rfl⟩ := lead h
    exact (single x _).trans (by simp)
  · intro i k j lt h
    obtain ⟨x,rfl,rfl⟩ := lead h
    exact (single x i).trans (by simp [lt.ne'])
  · intro i
    change (∀ j : Fin n, (j : WithTop (Fin n)) < l i → R i j = 0) ∧
      ∀ c : Fin n, l i = c → R i c ≠ 0
    dsimp [l]
    split
    next h =>
      have f := first h.choose
      rw [h.choose_spec] at f
      exact ⟨fun j hj => f.1 j (WithTop.coe_lt_coe.mp hj),
        fun c hc => (WithTop.coe_eq_coe.mp hc) ▸ f.2⟩
    next h =>
      refine ⟨?_, by simp⟩
      intro j _
      rw [entry]
      by_contra ne
      obtain ⟨x,hx,_⟩ := support i j ne
      exact h ⟨x,hx⟩

private theorem transfer (φ : K →+* L) (R : Matrix (Fin m) (Fin n) K)
    (l : Fin m → WithTop (Fin n)) (red : R.IsReducedRowEchelon) (p : R.IsPivotedBy l) :
    (R.map φ).IsReducedRowEchelon ∧ (R.map φ).IsPivotedBy l := by
  have zero {i j} : (R.map φ) i j = 0 ↔ R i j = 0 := by simp
  have lead {i j} (h : (R.map φ).IsLeadingEntry i j) : R.IsLeadingEntry i j :=
    ⟨fun k hk => zero.mp (h.1 k hk), mt zero.mpr h.2⟩
  have echelon : (R.map φ).IsRowEchelon := by
    intro i k lt j h
    exact zero.mpr (p.isRowEchelon lt fun c hc => zero.mp (h c hc))
  refine ⟨⟨echelon,?_,?_⟩,⟨echelon,?_⟩⟩
  · intro i c h
    simp [red.eq_one (lead h)]
  · intro i k j lt h
    exact zero.mpr (red.eq_zero lt (lead h))
  · intro i
    exact ⟨fun j hj => zero.mpr ((p.isPivotEntry i).1 j hj),
      fun c hc => mt zero.mp ((p.isPivotEntry i).2 c hc)⟩

private theorem solution (A : Matrix (Fin m) (Fin n) K) :
    (∃ v, v ≠ 0 ∧ A *ᵥ v = 0) ↔ A.rank < n := by
  have h := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_pi, Fintype.card_fin] at h
  rw [show A.rank < n ↔ 0 < finrank K (LinearMap.ker A.mulVecLin) by omega,
    Module.finrank_pos_iff]
  constructor
  · rintro ⟨v,hv,eq⟩
    exact ⟨⟨⟨v,eq⟩,0,fun h => hv (congrArg Subtype.val h)⟩⟩
  · intro h'
    obtain ⟨v,hv⟩ := exists_ne (0 : LinearMap.ker A.mulVecLin)
    exact ⟨v.val,fun h => hv (Subtype.ext h),v.property⟩

/-- lin.rank.extension-field.proof. A field embedding presents the subfield. -/
theorem extension (φ : K →+* L) (A : Matrix (Fin m) (Fin n) K) :
    A.rank = (A.map φ).rank ∧
    ((∃ v, v ≠ 0 ∧ (A.map φ) *ᵥ v = 0) → ∃ v, v ≠ 0 ∧ A *ᵥ v = 0) := by
  -- Step 1. Reduce over K.
  obtain ⟨P,l,u,red,p⟩ := reduce A
  -- Step 2. Map the unit with its inverse, then count the same pivots twice.
  have u' : IsUnit (P.map φ) := u.map φ.mapMatrix
  obtain ⟨_,p'⟩ := transfer φ (P*A) l red p
  rw [Matrix.map_mul] at p'
  have eq : A.rank = (A.map φ).rank := by
    rw [← rank_mul_eq_right_of_isUnit_det P A (P.isUnit_iff_isUnit_det.mp u),
      ← rank_mul_eq_right_of_isUnit_det (P.map φ) (A.map φ)
        ((P.map φ).isUnit_iff_isUnit_det.mp u'), p.rank_eq, p'.rank_eq]
  -- Step 3. Positive nullity descends.
  exact ⟨eq, fun h => (solution A).mpr (eq ▸ (solution _).mp h)⟩

end Arche.Lessons.Rank.Extension
