import Arche.Lessons.Astra.AbelianSmithNormalForm1.Corner
import Arche.Lessons.Astra.AbelianSmithNormalForm1.Diagonal
import Arche.Lessons.Astra.AbelianSmithNormalForm2.Conclusions

namespace Arche.Lessons.Astra.AbelianSmithNormalForm3.Quotient

open Arche.Lessons.Astra.AbelianSmithNormalForm1 Arche.Lessons.Astra.AbelianSmithNormalForm2
open Corner Shared Aligned Module

variable {m n k : ℕ}

/-- Read the quotient coordinates for a *given* Smith form, retaining the
correspondence of the first k coordinates with the original matrix entries. -/
private lemma data (A D : Mat m n) (P : Mat m m) (Q : Mat n n)
    (hp : IsUnit P) (hq : IsUnit Q) (e : D = P*A*Q) (s : Corner.Smith D k) :
    ∃ (h : k ≤ n) (a : Fin k → ℕ),
      Data (LinearMap.range A.vecMulLinear).toAddSubgroup h a ∧
      ∀ (i : Fin m) (j : Fin n), i.val = j.val → ∀ hj : j.val < k,
        D i j = (a ⟨j.val,hj⟩ : ℤ) := by
  have hm : k ≤ m := le_trans s.size (min_le_left _ _)
  have hn : k ≤ n := le_trans s.size (min_le_right _ _)
  let d : Fin n → ℤ := fun j =>
    if h : j.val < k then D ⟨j.val,lt_of_lt_of_le h hm⟩ j else 0
  have supp (j : Fin n) : d j ≠ 0 ↔ j.val < k := by
    unfold d
    split
    · rw [s.support]; simp
    · simp [*]
  have tail (j : Fin n) (h : m ≤ j.val) : d j = 0 := by
    exact not_ne_iff.mp (mt (supp j).mp (by omega))
  have diag (i : Fin m) (j : Fin n) :
      (P*A*Q) i j = if i.val = j.val then d j else 0 := by
    rw [← e]
    by_cases h : i.val = j.val
    · rw [ite_eq_left h]
      by_cases hj : j.val < k
      · unfold d
        rw [dite_eq_left hj]
        exact congrArg (fun t => D t j) (Fin.ext h)
      · have z := not_ne_iff.mp (mt (s.support i j).mp (by omega))
        simp [z,d,hj]
    · rw [ite_eq_right h]
      exact not_ne_iff.mp (mt (s.support i j).mp (fun p => h p.1))
  obtain ⟨B,_,C,hC⟩ := (Diagonal.coordinates A P Q d hp hq tail diag).1
  let idx : Fin k ≃ {j // d j ≠ 0} :=
    { toFun := fun i => ⟨Fin.castLE hn i,(supp _).mpr i.isLt⟩
      invFun := fun j => ⟨j.val.val,(supp _).mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val (i : Fin k) : d (Fin.castLE hn i) = D (Fin.castLE hm i) (Fin.castLE hn i) := by
    unfold d
    rw [dite_eq_left (show (Fin.castLE hn i).val < k from i.isLt)]
    rfl
  refine ⟨hn,fun i => (d (Fin.castLE hn i)).natAbs,⟨?_,?_,B,C.reindex idx.symm,?_⟩,?_⟩
  · intro i
    exact Int.natAbs_pos.mpr ((supp _).mpr i.isLt)
  · intro i j hij
    rw [Int.natAbs_dvd_natAbs,val,val]
    exact s.chain _ _ _ _ rfl rfl hij
  · intro i
    rw [Basis.reindex_apply,Equiv.symm_symm,hC]
    have pos : 0 ≤ d (Fin.castLE hn i) := by rw [val]; exact s.nonneg _ _
    rw [Int.natCast_natAbs,abs_of_nonneg pos]
    rfl
  · intro i j hij hj
    change D i j = ((d (Fin.castLE hn ⟨j.val,hj⟩)).natAbs : ℤ)
    rw [val,Int.natCast_natAbs,abs_of_nonneg (s.nonneg _ _)]
    exact congrArg (fun a => D a j) (Fin.ext hij)

/-- Delete the initial trivial factors by the coordinate restriction map. -/
private lemma strip (d : Fin k → ℕ) (pos : ∀ i, 0 < d i)
    (chain : ∀ i j, i ≤ j → d i ∣ d j) :
    ∃ t ≤ k, ∃ e : Fin (k-t) → ℕ, (∀ i,1 < e i) ∧ (∀ i j, i ≤ j → e i ∣ e j) ∧
      Nonempty (((i : Fin k) → ZMod (d i)) ≃+ ((i : Fin (k-t)) → ZMod (e i))) ∧
      (∀ i : Fin k, i.val < t → d i = 1) ∧
      (∀ i : Fin k, ∀ _ : t ≤ i.val, d i = e ⟨i.val-t,by omega⟩) := by
  classical
  have ex : ∃ t : ℕ, ∀ i : Fin k, t ≤ i.val → 1 < d i := ⟨k,by intros; omega⟩
  let t := Nat.find ex
  have ht : t ≤ k := Nat.find_min' ex (by intros; omega)
  have ones (i : Fin k) (hi : i.val < t) : d i = 1 := by
    have pi := pos i
    by_contra ne
    have hz : t ≤ i.val := Nat.find_min' ex (fun j hij =>
      lt_of_lt_of_le (show 1 < d i by omega) (Nat.le_of_dvd (pos j) (chain i j hij)))
    omega
  let f : Fin (k-t) → Fin k := fun i => ⟨t+i.val,by omega⟩
  let e := fun i => d (f i)
  refine ⟨t,ht,e,fun i => Nat.find_spec ex (f i) (Nat.le_add_right _ _),
    fun i j h => chain (f i) (f j) (Nat.add_le_add_left h t),?_,ones,?_⟩
  · let φ : ((i : Fin k) → ZMod (d i)) →+ ((i : Fin (k-t)) → ZMod (e i)) :=
      { toFun := fun x i => x (f i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    refine ⟨AddEquiv.ofBijective φ ⟨?_,?_⟩⟩
    · intro x y h
      funext i
      by_cases hi : i.val < t
      · have := ZMod.subsingleton_iff.mpr (ones i hi)
        exact Subsingleton.elim _ _
      · let j : Fin (k-t) := ⟨i.val-t,by omega⟩
        have he : i = f j := Fin.ext (by simp [f,j]; omega)
        rw [he]
        exact congrFun h j
    · intro y
      choose z hz using fun i => ZMod.intCast_surjective (y i)
      let a (i : Fin k) := if h : t ≤ i.val then z ⟨i.val-t,by omega⟩ else 0
      refine ⟨fun i => (a i : ZMod (d i)),funext fun i => ?_⟩
      change (a (f i) : ZMod (e i)) = y i
      have ae : a (f i) = z i := by
        unfold a
        rw [dite_eq_left (show t ≤ (f i).val by simp [f])]
        congr 1
        ext
        simp [f]
      rw [ae]
      exact hz i
  · intro i hi
    exact congrArg d (Fin.ext (by simp [f]; omega))

private lemma recover {F : Type*} [AddCommGroup F] {H : AddSubgroup F}
    {r s : ℕ} {hr : r ≤ n} {hs : s ≤ n} {a : Fin r → ℕ} {b : Fin s → ℕ}
    (ha : Data H hr a) (hb : Data H hs b) :
    (⟨r,a⟩ : Σ i, Fin i → ℕ) = ⟨s,b⟩ := by
  obtain ⟨t,ht,c,hc,cc,⟨f⟩,at1,atc⟩ := strip a ha.1 ha.2.1
  obtain ⟨u,hu,d,hd,dd,⟨g⟩,bu1,bud⟩ := strip b hb.1 hb.2.1
  obtain ⟨qa⟩ := Aligned.quotient ha
  obtain ⟨qb⟩ := Aligned.quotient hb
  let left : (F ⧸ H) ≃+ Model (n-r) c :=
    (qa.trans AddEquiv.prodComm).trans ((AddEquiv.refl _).prodCongr f)
  let right : (F ⧸ H) ≃+ Model (n-s) d :=
    (qb.trans AddEquiv.prodComm).trans ((AddEquiv.refl _).prodCongr g)
  obtain ⟨rank,eq⟩ := Conclusions.byRank.{0,0,0,0}.1 c d hc cc hd dd (left.symm.trans right)
  have len : r-t = s-u := congrArg Sigma.fst eq
  have rs : r = s := by omega
  have tu : t = u := by omega
  subst s u
  have cd : c = d := eq_of_heq (Sigma.mk.inj eq).2
  subst d
  have ab : a = b := by
    funext i
    rcases lt_or_ge i.val t with hi|hi
    · exact (at1 i hi).trans (bu1 i hi).symm
    · exact (atc i hi).trans (bud i hi).symm
  rw [ab]

/-- The common quotient determines the free rank and nontrivial factors.
Restoring the leading ones recovers the entire rectangular diagonal. -/
theorem fromTheQuotient {r s : ℕ} (A D E : Mat m n) (P P' : Mat m m) (Q Q' : Mat n n)
    (hp : IsUnit P) (hq : IsUnit Q) (hp' : IsUnit P') (hq' : IsUnit Q')
    (hD : D = P*A*Q) (hE : E = P'*A*Q') (d : Corner.Smith D r) (e : Corner.Smith E s) :
    r = s ∧ (∀ (i : Fin m) (j : Fin n), i.val = j.val → D i j = E i j) ∧ D = E := by
  obtain ⟨hr,a,ha,da⟩ := data A D P Q hp hq hD d
  obtain ⟨hs,b,hb,eb⟩ := data A E P' Q' hp' hq' hE e
  obtain ⟨rs,ab⟩ := Sigma.mk.inj (recover ha hb)
  subst s
  have eq : a = b := eq_of_heq ab
  subst b
  have same (i : Fin m) (j : Fin n) : D i j = E i j := by
    by_cases hi : i.val = j.val ∧ i.val < r
    · exact (da i j hi.1 (by omega)).trans (eb i j hi.1 (by omega)).symm
    · exact (not_ne_iff.mp (mt (d.support i j).mp hi)).trans
        (not_ne_iff.mp (mt (e.support i j).mp hi)).symm
  exact ⟨rfl,fun i j _ => same i j,Matrix.ext same⟩

end Arche.Lessons.Astra.AbelianSmithNormalForm3.Quotient
