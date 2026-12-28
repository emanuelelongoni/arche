import Arche.Lessons.Astra.LinearGlAndSl1.Shared
import Arche.Lessons.Astra.LinearGlAndSl1.Split

namespace Arche.Lessons.Astra.SolvableMixedSheet1.Column

open Arche.Lessons.Astra.LinearGlAndSl1 Shared Matrix
noncomputable section
variable {n : ℕ} {F : Type*} [Field F]

lemma diag (g : B n F) (i : Fin n) : g.val.val i i ≠ 0 :=
  Split.nonzero (B n F) (fun _ => Iff.rfl) g i

def mkB (x : M n F) (h : Upper x) (d : ∀ i, x i i ≠ 0) : B n F :=
  ⟨GeneralLinearGroup.mkOfDetNeZero x (by
    rw [det_of_isUpperTriangular h]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => d i)), h⟩

def cut (g : B (n+1) F) : B n F :=
  mkB (g.val.val.submatrix Fin.castSucc Fin.castSucc)
    (fun _ _ h => (show Upper g.val.val from g.property) _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
    (fun i => diag g i.castSucc)

def last (g : B (n+1) F) : Fˣ :=
  Units.mk0 (g.val.val (Fin.last n) (Fin.last n)) (diag g _)

def col (g : B (n+1) F) (i : Fin n) : F := g.val.val i.castSucc (Fin.last n)

lemma lower (g : B (n+1) F) (j : Fin n) : g.val.val (Fin.last n) j.castSucc = 0 :=
  (show Upper g.val.val from g.property) _ _ (Fin.castSucc_lt_last j)

lemma cut_mul (g h : B (n+1) F) : cut (g*h) = cut g * cut h := by
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  change (g.val.val * h.val.val) i.castSucc j.castSucc =
    ((cut g).val.val * (cut h).val.val) i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, lower, mul_zero, add_zero, Matrix.mul_apply]
  rfl

def drop : B (n+1) F →* B n F × Fˣ where
  toFun g := (cut g,last g)
  map_one' := by
    refine Prod.ext ?_ (Units.ext (Matrix.one_apply_eq _))
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (1 : M (n+1) F) i.castSucc j.castSucc = (1 : M n F) i j
    simp [Matrix.one_apply]
  map_mul' g h := Prod.ext (cut_mul g h)
    (Units.ext (Split.entry (B (n+1) F) (fun _ => Iff.rfl) g h (Fin.last n)))

lemma col_mul (g h : B (n+1) F) :
    col (g*h) = (cut g).val.val *ᵥ col h + (last h).val • col g := by
  funext i
  change (g.val.val*h.val.val) i.castSucc (Fin.last n) = _
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm _ (h.val.val _ _)]
  rfl

lemma blocks {g h : B (n+1) F} (e : drop g = drop h) (v : col g = col h) : g = h := by
  have a : cut g = cut h := congrArg Prod.fst e
  have b : last g = last h := congrArg Prod.snd e
  apply Subtype.ext
  apply Units.ext
  apply Matrix.ext
  intro i j
  refine Fin.lastCases ?_ (fun x => ?_) i
  · refine Fin.lastCases ?_ (fun y => ?_) j
    · exact congrArg Units.val b
    · exact (lower g y).trans (lower h y).symm
  · refine Fin.lastCases (congrFun v x) (fun y => ?_) j
    exact congrArg (fun k : B n F => k.val.val x y) a

def block (g : B n F) (a : Fˣ) (v : Fin n → F) : M (n+1) F :=
  Matrix.of fun i j => Fin.lastCases
    (motive := fun _ => F) (Fin.lastCases a.val (fun _ => 0) j)
    (fun x => Fin.lastCases (v x) (g.val.val x) j) i

def join (g : B n F) (a : Fˣ) (v : Fin n → F) : B (n+1) F :=
  mkB (block g a v) (by
    intro i j
    refine Fin.lastCases ?_ (fun x => ?_) i
    · refine Fin.lastCases ?_ (fun y => ?_) j <;> simp [block]
    · refine Fin.lastCases ?_ (fun y => ?_) j
      · intro h; exact (not_lt.mpr (Fin.le_last _) h).elim
      · intro h
        simpa [block] using (show Upper g.val.val from g.property) x y
          (Fin.castSucc_lt_castSucc_iff.mp h)) (by
    intro i
    refine Fin.lastCases ?_ (fun x => ?_) i
    · simp [block, a.ne_zero]
    · simpa [block] using diag g x)

lemma join_drop (g : B n F) (a : Fˣ) (v : Fin n → F) : drop (join g a v) = (g,a) := by
  apply Prod.ext
  · apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    change block g a v i.castSucc j.castSucc = g.val.val i j
    simp [block]
  · apply Units.ext
    change block g a v (Fin.last n) (Fin.last n) = a.val
    simp [block]

lemma join_col (g : B n F) (a : Fˣ) (v : Fin n → F) : col (join g a v) = v := by
  funext i
  change block g a v i.castSucc (Fin.last n) = v i
  simp [block]

lemma onto : Function.Surjective (drop (n := n) (F := F)) :=
  fun ⟨g,a⟩ => ⟨join g a 0, join_drop g a _⟩

lemma inKer (g : B (n+1) F) : g ∈ drop.ker ↔ cut g = 1 ∧ last g = 1 := by
  rw [MonoidHom.mem_ker]
  exact Prod.mk.injEq _ _ _ _ |>.to_iff

def kernelEquiv :
    (drop (n := n) (F := F)).ker ≃* Multiplicative (Fin n → F) where
  toFun g := Multiplicative.ofAdd (col g.val)
  invFun v := ⟨join 1 1 v.toAdd, MonoidHom.mem_ker.mpr (join_drop _ _ _)⟩
  left_inv g := by
    apply Subtype.ext
    apply blocks
    · exact (join_drop _ _ _).trans (MonoidHom.mem_ker.mp g.property).symm
    · exact join_col _ _ _
  right_inv v := congrArg Multiplicative.ofAdd (join_col _ _ v.toAdd)
  map_mul' g h := by
    change Multiplicative.ofAdd (col (g.val*h.val)) =
      Multiplicative.ofAdd (col g.val + col h.val)
    rw [col_mul, ((inKer _).mp g.property).1, ((inKer _).mp h.property).2]
    change Multiplicative.ofAdd ((1 : M n F) *ᵥ col h.val + (1:F) • col g.val) = _
    rw [one_mulVec, one_smul, add_comm]

noncomputable def quotientEquiv :
    (B (n+1) F ⧸ (drop (n := n) (F := F)).ker) ≃* B n F × Fˣ :=
  QuotientGroup.quotientKerEquivOfSurjective _ onto

lemma image_one {G H : Type*} [Group G] [Group H] (f : G →* H)
    (h : Subgroup.derivedSeries H n = ⊥) (g : G) (hg : g ∈ Subgroup.derivedSeries G n) :
    f g = 1 := by
  exact MonoidHom.mem_ker.mp (((Subgroup.derivedSeries G n).map_eq_bot_iff (f := f)).mp
    (le_bot_iff.mp ((Subgroup.map_derivedSeries_le_derivedSeries f n).trans h.le)) hg)

lemma target_bound (hn : 1 ≤ n) (h : Subgroup.derivedSeries (B n F) n = ⊥) :
    Subgroup.derivedSeries (B n F × Fˣ) n = ⊥ := by
  have hF : Subgroup.derivedSeries Fˣ n = ⊥ := by
    apply le_bot_iff.mp
    apply (Subgroup.derivedSeries_antitone Fˣ hn).trans
    rw [Subgroup.derivedSeries_one, commutator_eq_bot]
  apply le_bot_iff.mp
  intro z hz
  exact Subgroup.mem_bot.mpr (Prod.ext (image_one (MonoidHom.fst _ _) h z hz)
    (image_one (MonoidHom.snd _ _) hF z hz))

lemma bound (n : ℕ) (hn : 1 ≤ n) : Subgroup.derivedSeries (B n F) n = ⊥ := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _
    apply Subgroup.mem_centralizer_iff.mpr
    intro y _
    apply Subtype.ext
    apply Units.ext
    apply Matrix.ext
    intro i j
    change (y.val.val * x.val.val) i j = (x.val.val * y.val.val) i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, mul_comm]
  | succ n hn ih =>
    have ker : Subgroup.derivedSeries (B (n+1) F) n ≤ drop.ker := by
      rw [← Subgroup.map_eq_bot_iff, Subgroup.map_derivedSeries_eq onto]
      exact target_bound hn ih
    rw [Subgroup.derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    let a : (drop (n := n) (F := F)).ker := ⟨x, ker hx⟩
    let b : (drop (n := n) (F := F)).ker := ⟨y, ker hy⟩
    have eq : b*a = a*b := kernelEquiv.injective (by rw [map_mul, map_mul, mul_comm])
    exact congrArg Subtype.val eq

theorem certificate (F : Type*) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    (∀ g : GLn n F, g ∈ B n F ↔ Upper g.val) ∧ Group.IsSolvable (B n F) ∧
      Subgroup.derivedSeries (B n F) n = ⊥ :=
  ⟨fun _ => Iff.rfl, ⟨⟨n,bound n hn⟩⟩, bound n hn⟩

end
end Arche.Lessons.Astra.SolvableMixedSheet1.Column
