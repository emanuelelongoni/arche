import Mathlib.Algebra.Lie.DirectSum
import Arche.Lessons.LieRepresentations.Maps
import Arche.Lessons.LieRepresentations.Sl2Model
import Arche.Lessons.LieRepresentations.Weyl

/-! Auxiliary: a representation of sl₂(ℂ) of finite dimension is a direct sum of ladders, and
the number of ladders V_m is read from two eigenspaces of h (`ring.lie.sl2-reducible`).
The splitting is the theorem of Weyl, the parts are those of `ring.lie.sl2`. -/
namespace Arche.Lessons.LieRepresentations.Reducible
open LieAlgebras.Sl2 Sl2Model LieModule Module
open scoped DirectSum
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### sl₂(ℂ) has no solvable ideal except 0 -/
lemma eh : ⁅e,h⁆ = (-2:ℂ) • e := by rw [← lie_skew,he,neg_smul]
lemma fh : ⁅f,h⁆ = (2:ℂ) • f := by rw [← lie_skew,hf,neg_smul,neg_neg]
lemma fe : ⁅f,e⁆ = -h := by rw [← lie_skew,ef]

lemma all_of_h (I : LieIdeal ℂ L) (m : h ∈ I) : I = ⊤ := by
  have me : e ∈ I := by
    have t := I.lie_mem (x := e) m
    rw [eh] at t
    exact (I.toSubmodule.smul_mem_iff (by norm_num)).mp t
  have mf : f ∈ I := by
    have t := I.lie_mem (x := f) m
    rw [fh] at t
    exact (I.toSubmodule.smul_mem_iff (by norm_num)).mp t
  rw [eq_top_iff]
  intro x _
  rw [expand x]
  exact I.add_mem (I.add_mem (I.smul_mem _ m) (I.smul_mem _ me)) (I.smul_mem _ mf)

lemma simple (I : LieIdeal ℂ L) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (fun z => hI ((LieSubmodule.toSubmodule_eq_bot I).mp z))
  have hx : x ∈ I := hx
  by_cases b : x.val 0 1 = 0
  · by_cases c : x.val 1 0 = 0
    · -- x is a multiple of h
      have q := expand x
      rw [b,c,zero_smul,zero_smul,add_zero,add_zero] at q
      have a : x.val 0 0 ≠ 0 := fun a => nx (by rw [q,a,zero_smul])
      rw [q] at hx
      exact all_of_h I ((I.toSubmodule.smul_mem_iff a).mp hx)
    · -- [e,[e,x]] is a multiple of e
      have t := I.lie_mem (x := e) (I.lie_mem (x := e) hx)
      have q : ⁅e,⁅e,x⁆⁆ = (-2*x.val 1 0) • e := by
        conv_lhs => rw [expand x]
        simp only [lie_add,lie_smul,eh,ef,lie_self,smul_zero,lie_zero]
        module
      rw [q] at t
      have m : e ∈ I := (I.toSubmodule.smul_mem_iff (mul_ne_zero (by norm_num) c)).mp t
      apply all_of_h I
      have u := I.neg_mem (I.lie_mem (x := f) m)
      rwa [fe,neg_neg] at u
  · have t := I.lie_mem (x := f) (I.lie_mem (x := f) hx)
    have q : ⁅f,⁅f,x⁆⁆ = (-2*x.val 0 1) • f := by
      conv_lhs => rw [expand x]
      simp only [lie_add,lie_smul,fh,fe,lie_self,smul_zero,lie_zero,lie_neg]
      module
    rw [q] at t
    have m : f ∈ I := (I.toSubmodule.smul_mem_iff (mul_ne_zero (by norm_num) b)).mp t
    apply all_of_h I
    have u := I.lie_mem (x := e) m
    rwa [ef] at u

lemma noSolvable : LieAlgebras.Semisimple.NoSolvable L := by
  apply Maps.no_solvable _ simple
  apply all_of_h
  rw [← ef]
  exact LieSubmodule.lie_mem_lie trivial trivial

/-! ### The parts are ladders -/
section Sum
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]

/-- Every irreducible representation is a ladder (`ring.lie.sl2`). -/
lemma ladder_iso [IsIrreducible ℂ L V] : ∃ m : ℕ, Nonempty (Lad m ≃ₗ⁅ℂ,L⁆ V) := by
  have : Nontrivial V := nontrivial_of_isIrreducible ℂ L V
  obtain ⟨a,v,nv,ev,hv⟩ := highest (toEnd ℂ L V h) (toEnd ℂ L V e) relHE
  obtain ⟨m,T,-,inj,-,th,te,tf⟩ := embedding (toEnd ℂ L V h) (toEnd ℂ L V e) (toEnd ℂ L V f)
    hv ev nv relHF relEF
  let S : Lad m →ₗ⁅ℂ,L⁆ V := homOf T
    (fun x => by rw [lad_h]; exact LinearMap.congr_fun th x)
    (fun x => by rw [lad_e]; exact LinearMap.congr_fun te x)
    (fun x => by rw [lad_f]; exact LinearMap.congr_fun tf x)
  refine ⟨m,⟨Maps.equivOf S ⟨inj,Maps.surjective_of_ne S (x := ladBasis m 0) ?_⟩⟩⟩
  exact fun z => (ladBasis m).ne_zero 0 (inj (z.trans (map_zero T).symm))

/-- V is a direct sum of ladders. -/
lemma ladder_sum : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (m : ι → ℕ),
    Nonempty ((⨁ i, Lad (m i)) ≃ₗ⁅ℂ,L⁆ V) := by
  obtain ⟨-,ι,_,_,S,irr,int⟩ := Weyl.weyl (V := V) noSolvable
  choose m T using fun i => ladder_iso (V := S i)
  refine ⟨ι,inferInstance,inferInstance,m,?_⟩
  let T := fun i => (T i).some
  let A : (⨁ i, Lad (m i)) ≃ₗ[ℂ] ⨁ i, (S i).toSubmodule :=
    DFinsupp.mapRange.linearEquiv fun i => (T i).toLinearEquiv
  let B := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun i => (S i).toSubmodule) int
  let C := A.trans B
  have single (i) (x : Lad (m i)) : C (DirectSum.lof ℂ ι _ i x) = (T i x : V) := by
    change DirectSum.coeLinearMap (fun i => (S i).toSubmodule)
      (DFinsupp.mapRange (fun i x => T i x) (fun i => map_zero (T i)) (DFinsupp.single i x)) = _
    rw [DFinsupp.mapRange_single]
    exact DirectSum.coeLinearMap_lof _ _ _
  refine ⟨{ C with map_lie' := ?_ }⟩
  intro y x
  change C ⁅y,x⁆ = ⁅y,C x⁆
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [lie_add,map_add,map_add,lie_add,ha,hb]
  | of i a =>
    change C ⁅y,DirectSum.lieModuleOf ℂ ι L (fun i => Lad (m i)) i a⁆ = ⁅y,C (DirectSum.lof ℂ ι _ i a)⁆
    rw [← LieModuleHom.map_lie]
    change C (DirectSum.lof ℂ ι _ i ⁅y,a⁆) = _
    rw [single,single]
    exact congrArg Subtype.val ((T i).toLieModuleHom.map_lie y a)
end Sum

/-! ### Counting -/
/-- If H is diagonal in a basis, an eigenspace has as its dimension the number of the
basis vectors with this eigenvalue. -/
lemma diagonal {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] (b : Basis ι ℂ V)
    (H : Module.End ℂ V) (μ : ι → ℂ) (hb : ∀ i, H (b i) = μ i • b i) (c : ℂ) :
    finrank ℂ (H.eigenspace c) = Nat.card {i // μ i = c} := by
  classical
  have coord (x : V) (i : ι) : b.repr (H x) i = μ i * b.repr x i := by
    suffices b.coord i ∘ₗ H = μ i • b.coord i from LinearMap.congr_fun this x
    apply b.ext
    intro j
    simp only [LinearMap.comp_apply,hb,map_smul,LinearMap.smul_apply,Basis.coord_apply]
    by_cases q : j = i
    · subst j; rfl
    · simp [q]
  have s : H.eigenspace c = Submodule.span ℂ (Set.range fun i : {i // μ i = c} => b i) := by
    apply le_antisymm
    · intro x hx
      rw [← b.sum_repr x]
      apply Submodule.sum_mem
      intro i _
      by_cases q : μ i = c
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i,q⟩,rfl⟩)
      · have t := coord x i
        rw [Module.End.mem_eigenspace_iff.mp hx,map_smul,smul_apply,smul_eq_mul] at t
        have z : b.repr x i = 0 := by
          have : (μ i - c) * b.repr x i = 0 := by linear_combination -t
          exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr q)
        rw [z,zero_smul]; exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact Module.End.mem_eigenspace_iff.mpr (by rw [hb,i.property])
  rw [s,Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (b.linearIndependent.comp _ Subtype.val_injective)

/-- Among the weights of ladders with the tops m_i the number m occurs as often as m+2,
and once more for each ladder with the top m. -/
lemma tops {ι : Type*} [Fintype ι] (m : ι → ℕ) (n : ℕ) :
    Nat.card {p : Σ i, Fin (m i+1) // (m p.1:ℂ)-2*p.2.val = n} =
      Nat.card {i // m i = n} +
        Nat.card {p : Σ i, Fin (m i+1) // (m p.1:ℂ)-2*p.2.val = (n:ℂ)+2} := by
  have c1 (p : Σ i, Fin (m i+1)) : (m p.1:ℂ)-2*p.2.val = n ↔ m p.1 = n+2*p.2.val := by
    rw [sub_eq_iff_eq_add]; exact_mod_cast Iff.rfl
  have c2 (p : Σ i, Fin (m i+1)) : (m p.1:ℂ)-2*p.2.val = (n:ℂ)+2 ↔ m p.1 = n+2+2*p.2.val := by
    rw [sub_eq_iff_eq_add]; exact_mod_cast Iff.rfl
  rw [← Nat.card_sum]
  apply Nat.card_congr
  refine Equiv.symm (Equiv.ofBijective (Sum.elim (fun i => ⟨⟨i.val,0⟩,?_⟩)
    (fun p => ⟨⟨p.val.1,⟨p.val.2.val+1,?_⟩⟩,?_⟩)) ⟨?_,?_⟩)
  · rw [c1]; simpa using i.property
  · have := (c2 _).mp p.property; omega
  · rw [c1]; have := (c2 _).mp p.property
    simp only; omega
  · rintro (⟨i,hi⟩ | ⟨⟨i,j⟩,hp⟩) (⟨i',hi'⟩ | ⟨⟨i',j'⟩,hp'⟩) q
    · simp only [Sum.elim_inl,Subtype.mk.injEq,Sigma.mk.injEq] at q
      obtain ⟨rfl,-⟩ := q; rfl
    · simp only [Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,Sigma.mk.injEq] at q
      obtain ⟨rfl,q⟩ := q
      have := congrArg Fin.val (eq_of_heq q)
      simp at this
    · simp only [Sum.elim_inl,Sum.elim_inr,Subtype.mk.injEq,Sigma.mk.injEq] at q
      obtain ⟨rfl,q⟩ := q
      have := congrArg Fin.val (eq_of_heq q)
      simp at this
    · simp only [Sum.elim_inr,Subtype.mk.injEq,Sigma.mk.injEq] at q
      obtain ⟨rfl,q⟩ := q
      have := congrArg Fin.val (eq_of_heq q)
      obtain rfl : j = j' := Fin.ext (by simpa using this)
      rfl
  · rintro ⟨⟨i,⟨j,hj⟩⟩,hp⟩
    have t := (c1 _).mp hp
    cases j with
    | zero => exact ⟨.inl ⟨i,by simpa using t⟩,rfl⟩
    | succ j =>
      simp only at t
      exact ⟨.inr ⟨⟨i,⟨j,by omega⟩⟩,(c2 _).mpr (by simp only; omega)⟩,rfl⟩

/-- The basis of a direct sum of ladders, made of the bases of the ladders. -/
lemma sumBasis {ι : Type*} [DecidableEq ι] (m : ι → ℕ) (p : Σ i, Fin (m i+1)) :
    DFinsupp.basis (fun i => ladBasis (m i)) p = DFinsupp.single p.1 (ladBasis (m p.1) p.2) := by
  rw [Basis.apply_eq_iff]
  change (sigmaFinsuppLequivDFinsupp ℂ).symm
    (DFinsupp.mapRange (fun i => (ladBasis (m i)).repr) (fun i => map_zero _) _) = _
  rw [DFinsupp.mapRange_single,Basis.repr_self,LinearEquiv.symm_apply_eq]
  exact (sigmaFinsuppEquivDFinsupp_single p (1:ℂ)).symm

/-- The splitting into ladders together with the count of the ladders V_n. -/
theorem split_count {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule L V]
    [LieModule ℂ L V] [FiniteDimensional ℂ V] :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (m : ι → ℕ),
      Nonempty ((⨁ i, Lad (m i)) ≃ₗ⁅ℂ,L⁆ V) ∧
      ∀ n : ℕ, finrank ℂ ((toEnd ℂ L V h).eigenspace (n:ℂ)) =
        Nat.card {i // m i = n} + finrank ℂ ((toEnd ℂ L V h).eigenspace ((n:ℂ)+2)) := by
  obtain ⟨ι,_,_,m,⟨T⟩⟩ := ladder_sum (V := V)
  refine ⟨ι,inferInstance,inferInstance,m,⟨T⟩,fun n => ?_⟩
  let b : Basis (Σ i, Fin (m i+1)) ℂ V :=
    (DFinsupp.basis fun i => ladBasis (m i)).map T.toLinearEquiv
  have hb (p) : toEnd ℂ L V h (b p) = ((m p.1:ℂ)-2*p.2.val) • b p := by
    have q : b p = T (DirectSum.lieModuleOf ℂ ι L (fun i => Lad (m i)) p.1 (ladBasis _ p.2)) := by
      change T ((DFinsupp.basis fun i => ladBasis (m i)) p) = _
      rw [sumBasis]
      rfl
    rw [toEnd_apply_apply,q]
    have r := T.toLieModuleHom.map_lie h
      (DirectSum.lieModuleOf ℂ ι L (fun i => Lad (m i)) p.1 (ladBasis _ p.2))
    refine r.symm.trans ?_
    rw [← LieModuleHom.map_lie,basis_vec,h_vec,map_smul]
    exact map_smul T _ _
  rw [diagonal b _ _ hb,diagonal b _ _ hb,tops]
end
end Arche.Lessons.LieRepresentations.Reducible
