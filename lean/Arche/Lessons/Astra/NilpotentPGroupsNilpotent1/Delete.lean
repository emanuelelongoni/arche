import Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Shared
namespace Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Delete

open Matrix Subgroup Shared

variable (R : Type*) [CommRing R] {n : ℕ}

private abbrev block (a : Fin n → Fin (n+1)) (g : U R (n+1)) :=
  g.val.val.submatrix a a

private def cut (a : Fin n → Fin (n+1)) (ha : StrictMono a)
    (mul : ∀ g h : U R (n+1), block R a (g*h) = block R a g * block R a h) :
    U R (n+1) →* U R n :=
  let one : block R a 1 = 1 := Matrix.submatrix_one a ha.injective
  { toFun := fun g =>
      ⟨⟨block R a g,block R a g⁻¹,by rw [← mul,mul_inv_cancel,one],
        by rw [← mul,inv_mul_cancel,one]⟩,
       fun i j h => g.property.1 _ _ (ha h),fun i => g.property.2 (a i)⟩
    map_one' := Subtype.ext (Units.ext one)
    map_mul' := fun g h => Subtype.ext (Units.ext (mul g h)) }

private def left : U R (n+1) →* U R n :=
  cut R Fin.castSucc (fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr h) (by
    intro g h
    ext i j
    change (g.val.val * h.val.val) i.castSucc j.castSucc = _
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, h.property.1 _ _ (Fin.castSucc_lt_last j),
      mul_zero,add_zero]
    rfl)

private def right : U R (n+1) →* U R n :=
  cut R Fin.succ (fun _ _ h => Fin.succ_lt_succ_iff.mpr h) (by
    intro g h
    ext i j
    change (g.val.val * h.val.val) i.succ j.succ = _
    rw [Matrix.mul_apply,Fin.sum_univ_succ,g.property.1 _ _ (Fin.succ_pos i),
      zero_mul,zero_add]
    rfl)

private def both : U R (n+1) →* (U R n × U R n) := (left R).prod (right R)

private theorem corner (g : U R (n+2)) (hg : g ∈ (both R).ker) :
    ∃ t : R, g.val.val = 1 + Matrix.single 0 (Fin.last (n+1)) t := by
  rw [both,MonoidHom.ker_prod] at hg
  have hl : block R Fin.castSucc g = 1 :=
    congrArg (fun x : U R (n+1) => x.val.val) (MonoidHom.mem_ker.mp hg.1)
  have hr : block R Fin.succ g = 1 :=
    congrArg (fun x : U R (n+1) => x.val.val) (MonoidHom.mem_ker.mp hg.2)
  refine ⟨g.val.val 0 (Fin.last (n+1)),?_⟩
  ext i j
  rw [Matrix.add_apply,Matrix.single_apply]
  by_cases hj : j = Fin.last (n+1)
  · subst j
    cases i using Fin.cases with
    | zero => simp
    | succ i =>
      have h : g.val.val i.succ (Fin.last (n+1)) =
          (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) i (Fin.last n) :=
        congrArg (fun M => M i (Fin.last n)) hr
      rw [h]
      rw [ite_eq_right (fun e => (Fin.succ_ne_zero i) e.1.symm), add_zero, Matrix.one_apply, Matrix.one_apply]
      change (if i = Fin.last n then (1 : R) else 0) = if i.succ = (Fin.last n).succ then 1 else 0
      simp only [Fin.succ_inj]
  · rw [ite_eq_right (fun e => hj e.2.symm),add_zero]
    cases i using Fin.lastCases with
    | last =>
      have lt := lt_of_le_of_ne (Fin.le_last j) hj
      rw [g.property.1 _ _ lt, Matrix.one_apply_ne lt.ne']
    | cast i =>
      cases j using Fin.lastCases with
      | last => contradiction
      | cast j =>
        have h : g.val.val i.castSucc j.castSucc =
            (1 : Matrix (Fin (n+1)) (Fin (n+1)) R) i j :=
          congrArg (fun M => M i j) hl
        rw [h]
        simp [Matrix.one_apply]

private theorem central : (both R (n := n+1)).ker ≤ center (U R (n+2)) := by
  intro g hg
  obtain ⟨t,ht⟩ := corner R g hg
  apply Subgroup.mem_center_iff.mpr
  intro h
  apply Subtype.ext
  apply Units.ext
  change h.val.val * g.val.val = g.val.val * h.val.val
  rw [ht,Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.one_mul]
  congr 1
  ext i j
  by_cases hi : i = 0
  · subst i
    rw [Matrix.single_mul_apply_same]
    by_cases hj : j = Fin.last (n+1)
    · subst j
      rw [Matrix.mul_single_apply_same,h.property.2,h.property.2,one_mul,mul_one]
    · rw [Matrix.mul_single_apply_of_ne t _ _ _ _ hj,
        h.property.1 _ _ (lt_of_le_of_ne (Fin.le_last j) hj),mul_zero]
  · rw [Matrix.single_mul_apply_of_ne t _ _ _ _ hi]
    by_cases hj : j = Fin.last (n+1)
    · subst j
      rw [Matrix.mul_single_apply_same,h.property.1 _ _ (Fin.pos_of_ne_zero hi),zero_mul]
    · rw [Matrix.mul_single_apply_of_ne t _ _ _ _ hj]

theorem upper (n : ℕ) : lowerCentralSeries (⊤ : Subgroup (U R n)) (n-1) = ⊥ := by
  induction n with
  | zero =>
    apply eq_bot_iff.mpr
    intro g _
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    apply Units.ext
    ext i
    exact Fin.elim0 i
  | succ n ih =>
    cases n with
    | zero =>
      apply eq_bot_iff.mpr
      intro g _
      apply Subgroup.mem_bot.mpr
      apply Subtype.ext
      apply Units.ext
      ext i j
      rw [show j = i by omega]
      exact (g.property.2 i).trans (Matrix.one_apply_eq i).symm
    | succ n =>
      have hp : lowerCentralSeries (⊤ : Subgroup (U R (n+1) × U R (n+1))) n = ⊥ := by
        rw [top_lowerCentralSeries_prod,show lowerCentralSeries (⊤ : Subgroup (U R (n+1))) n = ⊥ from ih,
          bot_prod_bot]
      apply lowerCentralSeries_succ_eq_bot
      refine le_trans ((Subgroup.map_eq_bot_iff _ (f := both R)).mp ?_) (central R)
      rw [map_lowerCentralSeries,eq_bot_iff,← hp]
      exact lowerCentralSeries_mono _ le_top

/-- The map to the two smaller corners has central kernel. Restoring it adds at
most one to the class, and the chain of elementary commutators attains that bound. -/
theorem byDeletion [Nontrivial R] (n : ℕ) (hn : 1 ≤ n) :
    Group.IsNilpotent (U R n) ∧ Group.nilpotencyClass (U R n) = n - 1 := by
  have nil : Group.IsNilpotent (U R n) := nilpotent_iff_lowerCentralSeries.mpr ⟨_,upper R n⟩
  refine ⟨nil,le_antisymm (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mp (upper R n)) ?_⟩
  by_contra! h
  exact Shared.lower R (n := n) (by omega)
    (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr (by omega))

end Arche.Lessons.Astra.NilpotentPGroupsNilpotent1.Delete
