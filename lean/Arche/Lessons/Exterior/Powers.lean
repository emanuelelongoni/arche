import Mathlib

namespace Arche.Lessons.Exterior.Powers
noncomputable section
open Module Function
open scoped Classical

variable {K V X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] {n k : ℕ}

abbrev Rows (n k : ℕ) := Set.powersetCard (Fin n) k
def idx (S : Rows n k) := S.val.orderEmbOfFin (Set.powersetCard.card_eq S)

variable (b : Basis (Fin n) K V)

def wedge (k : ℕ) : V [⋀^Fin k]→ₗ[K] (Rows n k → K) :=
  AlternatingMap.pi fun S => Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun i => b.coord (idx S i))

lemma minor (v : Fin k → V) (S : Rows n k) :
    wedge b k v S = (Matrix.of fun i j => b.repr (v j) (idx S i)).det := by
  rw [← Matrix.det_transpose]
  rfl

lemma idxRange (S : Rows n k) : Set.range (idx S) = (S.val : Set (Fin n)) :=
  Finset.range_orderEmbOfFin _ _

lemma ordered (S : Rows n k) :
    wedge b k (b ∘ idx S) = Pi.basisFun K (Rows n k) S := by
  funext T
  rw [minor, Pi.basisFun_apply, Pi.single_apply]
  by_cases h : T = S
  · subst T
    rw [ite_eq_left rfl]
    convert Matrix.det_one (R := K) (n := Fin k) using 2
    ext i j
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  rw [ite_eq_right h]
  obtain ⟨x,hx,hs⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne T S).mp h
  obtain ⟨i, rfl⟩ := (idxRange T).ge (show x ∈ (T.val : Set (Fin n)) from hx)
  apply Matrix.det_eq_zero_of_row_eq_zero i
  intro j
  have hn : idx S j ≠ idx T i := fun e => hs ((idxRange S).le ⟨j,e⟩)
  simp [Finsupp.single_apply, hn]

lemma sortIndices (a : Fin k → Fin n) (ha : Injective a) :
    ∃ (S : Rows n k) (σ : Equiv.Perm (Fin k)), a = idx S ∘ σ := by
  let S := Set.powersetCard.ofFinEmb k (Fin n) ⟨a,ha⟩
  have hr : Set.range (idx S) = Set.range a :=
    (idxRange S).trans (Set.powersetCard.coe_ofFinEmb _ _ _)
  choose g hg using fun j => hr.ge (Set.mem_range_self (f := a) j)
  have hi : Injective g := fun i j h => ha ((hg i).symm.trans ((congrArg _ h).trans (hg j)))
  exact ⟨S, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi), (funext hg).symm⟩

-- Expand in each slot. Repetitions vanish, and all terms with the same
-- index set acquire the same permutation sign on the two sides.
lemma expansion (f g : V [⋀^Fin k]→ₗ[K] X)
    (h : ∀ S : Rows n k, f (b ∘ idx S) = g (b ∘ idx S)) (v : Fin k → V) :
    f v = g v := by
  suffices he : f.toMultilinearMap = g.toMultilinearMap from
    congrArg (fun m : MultilinearMap (RingHom.id K) (fun _ : Fin k => V) X => m v) he
  apply Basis.ext_multilinear (fun _ => b)
  intro a
  change f (b ∘ a) = g (b ∘ a)
  by_cases ha : Injective a
  · obtain ⟨S,σ,rfl⟩ := sortIndices a ha
    rw [← comp_assoc, f.map_perm, g.map_perm, h]
  have hn : ¬Injective (b ∘ a) := fun hi => ha hi.of_comp
  rw [f.map_eq_zero_of_not_injective _ hn, g.map_eq_zero_of_not_injective _ hn]

def Factors (p : V [⋀^Fin k]→ₗ[K] Y) (X : Type*) [AddCommGroup X] [Module K X] :=
  ∀ f : V [⋀^Fin k]→ₗ[K] X, ∃! L : Y →ₗ[K] X, ∀ v, L (p v) = f v

/-- lin.exterior.power.proof, step 2. -/
theorem universal (k : ℕ) : Factors (wedge b k) X := by
  intro f
  let B := Pi.basisFun K (Rows n k)
  have unique : ∀ L M : (Rows n k → K) →ₗ[K] X,
      (∀ v, L (wedge b k v) = M (wedge b k v)) → L = M := by
    intro L M h
    apply B.ext
    intro S
    rw [show B S = _ from (ordered b S).symm]
    apply h
  let L := B.constr K (fun S => f (b ∘ idx S))
  have fac : ∀ v, L (wedge b k v) = f v := by
    apply expansion b (L.compAlternatingMap (wedge b k)) f
    intro S
    change L (wedge b k (b ∘ idx S)) = _
    rw [ordered]
    exact B.constr_basis K _ S
  exact ⟨L,fac,fun M hm => unique M L fun v => (hm v).trans (fac v).symm⟩

variable {p : V [⋀^Fin k]→ₗ[K] X} {q : V [⋀^Fin k]→ₗ[K] Y}

lemma composite (hp : Factors p X) (L : X →ₗ[K] Y) (M : Y →ₗ[K] X)
    (hl : ∀ v, L (p v) = q v) (hm : ∀ v, M (q v) = p v) :
    M.comp L = LinearMap.id :=
  (hp p).unique (fun v => by rw [LinearMap.comp_apply, hl, hm]) (fun _ => rfl)

/-- lin.exterior.power.proof, step 3. Only the four relevant instances
of the universal properties are needed. -/
theorem uniqueIso (px : Factors p X) (py : Factors p Y)
    (qx : Factors q X) (qy : Factors q Y) :
    ∃! e : X ≃ₗ[K] Y, ∀ v, e (p v) = q v := by
  obtain ⟨L,hl,_⟩ := py q
  obtain ⟨M,hm,_⟩ := qx p
  let e : X ≃ₗ[K] Y := { L with
    invFun := M
    left_inv := fun x => DFunLike.congr_fun (composite px L M hl hm) x
    right_inv := fun y => DFunLike.congr_fun (composite qy M L hm hl) y }
  refine ⟨e,hl,fun d hd => ?_⟩
  have he : d.toLinearMap = L := (py q).unique hd hl
  exact LinearEquiv.ext fun x => DFunLike.congr_fun he x

/-- lin.exterior.power.proof, step 4, including the dimension. -/
theorem productsBasis (px : Factors p X) (pc : Factors p (Rows n k → K)) :
    (∃ B : Basis (Rows n k) K X, ∀ S, B S = p (b ∘ idx S)) ∧
    finrank K X = n.choose k := by
  obtain ⟨e,he,_⟩ := uniqueIso (universal b k) (universal b k) pc px
  let B := (Pi.basisFun K (Rows n k)).map e
  constructor
  · refine ⟨B,fun S => ?_⟩
    change e (Pi.basisFun K (Rows n k) S) = _
    rw [← ordered b S,he]
  · rw [finrank_eq_card_basis B, ← Nat.card_eq_fintype_card, Set.powersetCard.card,
      Nat.card_fin]

/-- lin.exterior.power.proof. For arbitrary target X and any competing pair
q, the minor construction gives the factorization, comparison and bases. -/
theorem power (X : Type*) [AddCommGroup X] [Module K X]
    (q : V [⋀^Fin k]→ₗ[K] Y) :
    Factors (wedge b k) X ∧
    (Factors q Y → Factors q (Rows n k → K) →
      ∃! e : (Rows n k → K) ≃ₗ[K] Y, ∀ v, e (wedge b k v) = q v) ∧
    (∀ d : Basis (Fin n) K V, ∃ B : Basis (Rows n k) K (Rows n k → K),
      ∀ S, B S = wedge b k (d ∘ idx S)) ∧
    finrank K (Rows n k → K) = n.choose k := by
  refine ⟨universal b k, fun hy hc => uniqueIso (universal b k) (universal b k) hc hy,
    fun d => (productsBasis d (universal b k) (universal b k)).1,
    (productsBasis b (universal b k) (universal b k)).2⟩


include b in
lemma independent (px : Factors p X) (pc : Factors p (Rows n k → K)) (v : Fin k → V) :
    p v ≠ 0 ↔ LinearIndependent K v := by
  constructor
  · intro hn
    by_contra hd
    obtain ⟨s,g,h,i,hi,hg⟩ := not_linearIndependent_iff.mp hd
    have hz : p (update v i (g i • v i)) = 0 := by
      rw [← Finset.insert_erase hi, Finset.sum_insert (s.notMem_erase i),
        add_eq_zero_iff_eq_neg] at h
      rw [h,p.map_update_neg,p.map_update_sum,neg_eq_zero]
      apply Finset.sum_eq_zero
      intro j hj
      rw [p.map_update_smul,p.map_update_self _ (Finset.mem_erase.mp hj).1.symm,smul_zero]
    rw [p.map_update_smul,update_eq_self,smul_eq_zero] at hz
    exact hn (hz.resolve_left hg)
  · intro hv
    let B := Basis.extend hv.linearIndepOn_id
    let e := B.indexEquiv b
    let a := fun j => e ⟨v j, Basis.subset_extend hv.linearIndepOn_id (Set.mem_range_self j)⟩
    have ha : Injective a := fun i j h => hv.injective (congrArg Subtype.val (e.injective h))
    have hv' : v = B.reindex e ∘ a := by
      funext j
      simp [a,B]
    obtain ⟨D,hD⟩ := (productsBasis (B.reindex e) px pc).1
    obtain ⟨S,σ,hσ⟩ := sortIndices a ha
    rw [hv',hσ,← comp_assoc,p.map_perm,← hD]
    intro hz
    have hh := congrArg (fun x : X => (Equiv.Perm.sign σ)⁻¹ • x) hz
    simp only [inv_smul_smul, smul_zero] at hh
    exact D.ne_zero S hh


lemma sameSpan (v w : Fin k → V)
    (h : Submodule.span K (Set.range v) = Submodule.span K (Set.range w)) :
    ∃ c : K, p w = c • p v := by
  have hw (j : Fin k) : w j ∈ Submodule.span K (Set.range v) := by
    rw [h]
    exact Submodule.subset_span (Set.mem_range_self j)
  choose C hC using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (hw j)
  let E := Pi.basisFun K (Fin k)
  let L := E.constr K v
  have hc : L ∘ C = w := by
    funext j
    unfold L
    rw [comp_apply, Basis.constr_apply_fintype]
    exact hC j
  let f := p.compLinearMap L
  let g := (LinearMap.toSpanSingleton K X (p v)).compAlternatingMap
    (Matrix.detRowAlternating (n := Fin k))
  have he : f E = g E := by
    change p (L ∘ E) = (Matrix.of (⇑E)).det • p v
    have hid : Matrix.of (⇑E) = (1 : Matrix (Fin k) (Fin k) K) := by
      ext i j
      simp [E,Pi.single_apply,Matrix.one_apply,eq_comm]
    have hv : L ∘ E = v := funext fun i => E.constr_basis K v i
    rw [hv,hid,Matrix.det_one,one_smul]
  have hall : f C = g C := by
    apply expansion E
    intro S
    have hu : S.val = Finset.univ := Finset.eq_univ_of_card S.val
      ((Set.powersetCard.card_eq S).trans (Fintype.card_fin k).symm)
    have hi : ⇑(idx S) = id := (Finset.orderEmbOfFin_unique
      (Set.powersetCard.card_eq S) (f := id) (by simp [hu]) strictMono_id).symm
    rw [hi,comp_id]
    exact he
  refine ⟨(Matrix.of C).transpose.det, ?_⟩
  rw [Matrix.det_transpose,← hc]
  exact hall

/-- lin.exterior.decomposable.proof. The same construction in degree k+1
supplies the extra factor, even when that coordinate space is zero. -/
theorem decomposable (v w : Fin k → V) :
    (wedge b k v ≠ 0 ↔ LinearIndependent K v) ∧
    (wedge b k v ≠ 0 → wedge b k w ≠ 0 →
      ((∃ c : K, wedge b k w = c • wedge b k v) ↔
       Submodule.span K (Set.range v) = Submodule.span K (Set.range w))) := by
  have step (m : ℕ) (u : Fin m → V) :=
    independent b (universal b m) (universal b m) u
  refine ⟨step k v,fun hv hw => ⟨?_,sameSpan v w⟩⟩
  rintro ⟨c,hc⟩
  have hn : c ≠ 0 := by
    rintro rfl
    exact hw (hc.trans (zero_smul _ _))
  ext x
  obtain ⟨L,hL,_⟩ := universal b k ((wedge b (k+1)).curryLeft x)
  have hz : wedge b (k+1) (Fin.cons x w) = c • wedge b (k+1) (Fin.cons x v) := by
    change (wedge b (k+1)).curryLeft x w = c • (wedge b (k+1)).curryLeft x v
    rw [← hL,← hL,hc,map_smul]
  have test (u : Fin k → V) (hu : wedge b k u ≠ 0) :
      x ∈ Submodule.span K (Set.range u) ↔ wedge b (k+1) (Fin.cons x u) = 0 := by
    apply not_iff_not.mp
    change x ∉ Submodule.span K (Set.range u) ↔ wedge b (k+1) (Fin.cons x u) ≠ 0
    rw [step,linearIndependent_finCons,and_iff_right ((step k u).mp hu)]
  rw [test v hv,test w hw,hz,smul_eq_zero,or_iff_right hn]

end
end Arche.Lessons.Exterior.Powers

