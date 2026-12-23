import Mathlib

namespace Arche.Lessons.Galois.ArtinSchreier

open IntermediateField Module Polynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L]

-- A relation shorter than the orbit would contradict independence of field maps.
private lemma shortRelation (s : Gal(L/K)) [FiniteDimensional K L]
    (q : K[X]) (low : q.natDegree < orderOf s) (van : aeval s.toLinearMap q = 0) :
    q = 0 := by
  have inj := Subtype.val_injective.comp (finEquivPowers (isOfFinOrder_of_finite s)).injective
  have li := ((linearIndependent_algHom_toLinearMap' K L L).comp _
    AlgEquiv.coe_toAlgHom_injective).comp _ inj
  rw [aeval_eq_sum_range' low, ← Fin.sum_univ_eq_sum_range] at van
  simp_rw [← AlgEquiv.pow_toLinearMap] at van
  have lead := Fintype.linearIndependent_iff.mp li (fun i => q.coeff i.val) van ⟨_,low⟩
  simpa using lead

variable {p : ℕ} [hp : Fact p.Prime] [CharP K p]

/-- fld.galois.artin-schreier.proof (a). Take the penultimate nonzero difference. -/
theorem difference [IsGalois K L] (degree : finrank K L = p) :
    ∃ a : L, K⟮a⟯ = ⊤ ∧ a^p - a ∈ Set.range (algebraMap K L) := by
  have two := hp.out.two_le
  have := FiniteDimensional.of_finrank_pos (degree.symm ▸ hp.out.pos : 0 < finrank K L)
  have card := (IsGalois.card_aut_eq_finrank K L).trans degree
  obtain ⟨s,gen⟩ := isCyclic_of_prime_card card
  have ord := (orderOf_eq_card_of_forall_mem_zpowers gen).trans card
  let D := s.toLinearMap - 1
  have chD : CharP (Module.End K L) p := charP_of_injective_algebraMap (algebraMap K (Module.End K L)).injective p
  have nil : D^p = 0 := by
    unfold D
    rw [sub_pow_char_of_commute p (Commute.one_right _), ← AlgEquiv.pow_toLinearMap,
      ← ord,pow_orderOf_eq_one,one_pow]
    simp
  have nz : D^(p-1) ≠ 0 := by
    intro van
    have low : ((X - 1 : K[X])^(p-1)).natDegree < orderOf s := by
      rw [ord,natDegree_pow,← C_1 (R := K),natDegree_X_sub_C]; omega
    exact (monic_X_sub_C (1:K) |>.pow (p-1)).ne_zero (by
      simpa using shortRelation s _ low (by simpa [D] using van))
  obtain ⟨b,hb⟩ : ∃ b : L, (D^(p-1)) b ≠ 0 := by
    by_contra! h
    exact nz (LinearMap.ext h)
  let c := (D^(p-1)) b
  have fix (x : L) (hx : s x = x) : x ∈ Set.range (algebraMap K L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed x).mpr
    intro t
    obtain ⟨i,rfl : s^i = t⟩ := mem_powers_iff_mem_zpowers.mpr (gen t)
    induction i with
    | zero => rfl
    | succ i ih => rw [pow_succ',AlgEquiv.mul_apply,ih,hx]
  have sc : s c = c := by
    apply sub_eq_zero.mp
    change D ((D^(p-1)) b) = 0
    rw [← mul_apply_eq_comp,← pow_succ',Nat.sub_add_cancel (by omega),nil]; rfl
  have base := fix c sc
  let a := (D^(p-2)) b / c
  have sa : s a = a + 1 := by
    have e : s ((D^(p-2)) b) - (D^(p-2)) b = c := by
      change D ((D^(p-2)) b) = _
      rw [← mul_apply_eq_comp,← pow_succ',show p-2+1=p-1 by omega]
    unfold a
    rw [map_div₀, sc, sub_eq_iff_eq_add.mp e,add_div,div_self (show c ≠ 0 from hb),add_comm]
  have ch : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have fixed := fix (a^p-a) (by rw [map_sub,map_pow,sa,add_pow_char,one_pow]; ring)
  refine ⟨a,?_,fixed⟩
  rcases (isSimpleOrder_of_finrank_prime K L (degree.symm ▸ hp.out)).eq_bot_or_eq_top K⟮a⟯ with h|h
  · have mem := mem_adjoin_simple_self K a
    rw [h,mem_bot] at mem
    obtain ⟨k,hk⟩ := mem
    rw [← hk,s.commutes] at sa
    simp at sa
  · exact h

private lemma sumForm (a : L) (S : Multiset L)
    (h : ∀ x ∈ S, ∃ k : K, x = a + algebraMap K L k) :
    ∃ m : K, S.sum = S.card * a + algebraMap K L m := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @cons x S ih =>
    obtain ⟨k,r⟩ := h x (by simp)
    obtain ⟨m,e⟩ := ih (fun y hy => h y (by simp [hy]))
    refine ⟨k+m,?_⟩
    rw [Multiset.sum_cons,Multiset.card_cons,e,r,map_add,Nat.cast_add,Nat.cast_one]
    ring

/-- fld.galois.artin-schreier.proof (b). Use the monic minimal factor and its root sum. -/
theorem translates (c : K) (none : ∀ x : K, x^p-x ≠ c) (a : L)
    (root : a^p-a = algebraMap K L c) :
    Irreducible (X^p-X-C c) ∧ IsGalois K K⟮a⟯ ∧ IsCyclic Gal(K⟮a⟯/K) ∧
      Nat.card Gal(K⟮a⟯/K) = p := by
  classical
  have two := hp.out.two_le
  let f : K[X] := X^p-X-C c
  have mon : f.Monic := by
    unfold f
    rw [sub_sub]
    apply monic_X_pow_sub
    rw [degree_X_add_C]; exact_mod_cast hp.out.one_lt
  have deg : f.natDegree = p := by
    unfold f
    rw [sub_sub,natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.out.one_lt]),natDegree_X_pow]
  have van : aeval a f = 0 := by simp [f,root]
  have integral : IsIntegral K a := ⟨f,mon,van⟩
  have := IntermediateField.adjoin.finiteDimensional integral
  let E := K⟮a⟯
  let b : E := AdjoinSimple.gen K a
  let ι := algebraMap K E
  have bv : aeval b f = 0 := by
    apply E.val.injective
    simp [f,b,E,root]
  have ch : CharP E p := charP_of_injective_algebraMap ι.injective p
  let j := ZMod.castHom (dvd_refl p) K
  let r : ZMod p → E := fun i => b + ι (j i)
  have inj : Function.Injective r := fun _ _ h => j.injective (ι.injective (add_left_cancel h))
  let S := Finset.univ.image r
  have size : S.card = p := by simp [S,Finset.card_image_of_injective _ inj,ZMod.card]
  have ne := (mon.map ι).ne_zero
  have roots : (f.map ι).roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ (by rw [size,natDegree_map,deg]) ne
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have e : b^p-b-ι c = 0 := by simpa [f,ι] using bv
    simp only [f,r,Polynomial.map_sub,Polynomial.map_pow,map_X,map_C,eval_sub,eval_pow,eval_X,eval_C]
    rw [add_pow_char,← map_pow,← map_pow,ZMod.pow_card]
    linear_combination e
  have split : (f.map ι).Splits := splits_iff_card_roots.mpr (by rw [roots,natDegree_map,deg]; exact size)
  let g := minpoly K a
  have gm : g.Monic := minpoly.monic integral
  have dvd : g ∣ f := minpoly.dvd K a van
  have eq : f = g := by
    apply eq_of_monic_of_dvd_of_natDegree_le gm mon dvd
    rw [deg]
    by_contra! low
    have dv := Polynomial.map_dvd ι dvd
    have gs := split.of_dvd ne dv
    obtain ⟨m,hm⟩ := sumForm (K := K) b (g.map ι).roots (by
      intro x hx
      have mem := Multiset.mem_of_le (Polynomial.roots.le_of_dvd ne dv) hx
      rw [roots] at mem
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp (show x ∈ S from mem)
      exact ⟨j i,hi.symm⟩)
    rw [← gs.natDegree_eq_card_roots,natDegree_map] at hm
    have sum := gs.nextCoeff_eq_neg_sum_roots_of_monic (gm.map ι)
    rw [nextCoeff_map ι.injective,hm] at sum
    have pos : 0 < g.natDegree := minpoly.natDegree_pos integral
    have dn : (g.natDegree : E) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff E p]
      exact Nat.not_dvd_of_pos_of_lt pos low
    let x : K := (-g.nextCoeff-m)/g.natDegree
    have xb : ι x = b := by
      unfold x
      rw [map_div₀,map_sub,map_neg,map_natCast,div_eq_iff dn,sum]
      ring
    apply none x
    apply ι.injective
    rw [map_sub,map_pow,xb]
    exact sub_eq_zero.mp (by simpa [f,ι] using bv)
  have irr : Irreducible f := eq.symm ▸ minpoly.irreducible integral
  have sep : f.Separable := (separable_iff_derivative_ne_zero irr).mpr (by
    simp [f,derivative_X_pow])
  have sf : IsSplittingField K E f := by
    refine ⟨split,top_unique ?_⟩
    have top := (adjoin.powerBasis integral).adjoin_gen_eq_top
    rw [adjoin.powerBasis_gen] at top
    rw [← top]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (mem_rootSet.mpr ⟨mon.ne_zero,bv⟩))
  have gal := IsGalois.of_separable_splitting_field (E := E) sep
  have card : Nat.card Gal(E/K) = p := by
    rw [IsGalois.card_aut_eq_finrank,adjoin.finrank integral,← show f = minpoly K a from eq,deg]
  exact ⟨irr,gal,isCyclic_of_prime_card card,card⟩

/-- fld.galois.artin-schreier.proof (b). Irreducibility requires no given extension. -/
theorem irreducible (c : K) (none : ∀ x : K, x^p-x ≠ c) :
    Irreducible (X^p-X-C c) := by
  have deg : (X^p-X-C c).natDegree = p := by
    rw [sub_sub,natDegree_sub_eq_left_of_natDegree_lt (by simp [hp.out.one_lt]),natDegree_X_pow]
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure K) (X^p-X-C c)
    (fun h => hp.out.ne_zero (deg.symm.trans (by simp [Polynomial.natDegree,h])))
  exact (translates c none a (sub_eq_zero.mp (by simpa using ha))).1

/-- fld.galois.artin-schreier.proof. Both directions over a field of characteristic p. -/
theorem classification (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] :
    (∀ (L : Type) [Field L] [Algebra K L] [IsGalois K L], finrank K L = p →
      ∃ a : L, K⟮a⟯ = ⊤ ∧ a^p - a ∈ Set.range (algebraMap K L)) ∧
    (∀ c : K, (∀ x : K, x^p-x ≠ c) →
      Irreducible (X^p-X-C c) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (a : L), a^p-a = algebraMap K L c →
        IsGalois K K⟮a⟯ ∧ IsCyclic Gal(K⟮a⟯/K) ∧ Nat.card Gal(K⟮a⟯/K) = p) := by
  constructor
  · intro L _ _ _ d
    exact difference d
  · intro c h
    refine ⟨irreducible c h,?_⟩
    intro L _ _ a ha
    exact (translates c h a ha).2

end Arche.Lessons.Galois.ArtinSchreier
