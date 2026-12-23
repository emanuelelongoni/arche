import Arche.Lessons.LieAlgebras.OneHeight

/-! ring.lie.sl2-reducible.proof: every representation of `sl₂(ℂ)` of finite dimension is a direct sum of
the `V_m`, and the number of the summands `V_m` is a difference of dimensions of eigenspaces of `h`. -/
noncomputable section
namespace Arche.Lessons.LieAlgebras.Reducible
open Module Module.End
open Sl2 (Space up down wt unitVec)
open Shared Casimir OneHeight
attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Step 2. `V` is the direct sum of the generalised eigenspaces of `C`. They are invariant, and by steps
3 and 4 each of them is a direct sum of copies of one `V_m`. -/
theorem decompose {H E F : Module.End ℂ V} (t : Triple H E F) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → ℕ) (T : (∀ i, Space (l i)) ≃ₗ[ℂ] V),
      (∀ x, T (each (fun i => wt (l i)) x) = H (T x)) ∧
      (∀ x, T (each (fun i => up (l i)) x) = E (T x)) ∧
      ∀ x, T (each (fun i => down (l i)) x) = F (T x) := by
  classical
  let C := casimir H E F
  let X := maxGenEigenspace C
  have ind : iSupIndep X := independent_maxGenEigenspace C
  have top : ⨆ c, X c = ⊤ := iSup_maxGenEigenspace_eq_top C
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep ind
  let s := {c // X c ≠ ⊥}
  have : Fintype s := fin.fintype
  -- one generalised eigenspace
  have part (c : ℂ) : ∃ (r m : ℕ) (T : (Fin r → Space m) ≃ₗ[ℂ] X c),
      (∀ x, (T (each (fun _ => wt m) x)).val = H (T x)) ∧
      (∀ x, (T (each (fun _ => up m) x)).val = E (T x)) ∧
      ∀ x, (T (each (fun _ => down m) x)).val = F (T x) := by
    obtain ⟨ch,ce,cf⟩ := commutes t
    have sh := mapsTo_maxGenEigenspace_of_comm ch c
    have se := mapsTo_maxGenEigenspace_of_comm ce c
    have sf := mapsTo_maxGenEigenspace_of_comm cf c
    have t' := t.restrict (S := X c) sh se sf
    obtain ⟨ls,chain⟩ := chainExists t'
    -- `C - c` is nilpotent there
    have nil : ∀ x, ((casimir (H.restrict sh) (E.restrict se) (F.restrict sf) - c • 1) ^
        finrank ℂ V) x = 0 := by
      intro x
      have pow (n : ℕ) : (((casimir (H.restrict sh) (E.restrict se) (F.restrict sf) - c • 1) ^ n) x).val =
          ((C - c • 1) ^ n) x.val := by
        induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih]; rfl
      apply Subtype.ext
      rw [pow]
      have (y : V) (hy : y ∈ maxGenEigenspace C c) : ((C - c • 1) ^ finrank ℂ V) y = 0 := by
        rwa [maxGenEigenspace_eq_genEigenspace_finrank,mem_genEigenspace_nat,LinearMap.mem_ker] at hy
      exact this _ x.prop
    have value := chainValue nil chain
    obtain ⟨m,all⟩ : ∃ m, ∀ l ∈ ls, l = m := by
      cases ls with
      | nil => exact ⟨0,by simp⟩
      | cons m ls => exact ⟨m,fun l hl => valueInj ((value l hl).trans (value m (by simp)).symm)⟩
    obtain ⟨T,a,b,d⟩ := split t' chain all
    exact ⟨_,m,T,fun x => congrArg Subtype.val (a x),fun x => congrArg Subtype.val (b x),
      fun x => congrArg Subtype.val (d x)⟩
  choose r m T th te tf using part
  -- put the parts together
  let S : (∀ i : Σ c : s, Fin (r c), Space (m i.1)) →ₗ[ℂ] V :=
    ∑ c : s, (X c).subtype.comp ((T c).toLinearMap.comp
      (LinearMap.pi fun j => LinearMap.proj (⟨c,j⟩ : Σ c : s, Fin (r c))))
  have Sx (x) : S x = ∑ c : s, (T c (fun j => x ⟨c,j⟩)).val := by
    simp only [S,LinearMap.sum_apply]; rfl
  have ind' : iSupIndep fun c : s => X c := ind.comp Subtype.val_injective
  have inj : Function.Injective S := by
    rw [← LinearMap.ker_eq_bot,eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker,Sx] at hx
    have z := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp ind' Finset.univ
      (fun c => (T c (fun j => x ⟨c,j⟩)).val) (fun c _ => (T c _).prop) hx
    refine (Submodule.mem_bot ℂ).mpr (funext fun ⟨c,j⟩ => ?_)
    have : T c (fun j => x ⟨c,j⟩) = 0 := Subtype.ext (z c (Finset.mem_univ c))
    exact congrFun ((map_eq_zero_iff _ (T c).injective).mp this) j
  have onto : Function.Surjective S := by
    rw [← LinearMap.range_eq_top,eq_top_iff,← top]
    refine iSup_le fun c y hy => ?_
    by_cases ne : X c = ⊥
    · rw [ne,Submodule.mem_bot] at hy
      rw [hy]; exact Submodule.zero_mem _
    let c' : s := ⟨c,ne⟩
    let x : ∀ i : Σ c : s, Fin (r c), Space (m i.1) := fun ⟨a,j⟩ =>
      if h : a = c' then (T a).symm ⟨y,h ▸ hy⟩ j else 0
    refine ⟨x,?_⟩
    rw [Sx,Finset.sum_eq_single c']
    · have : (fun j => x ⟨c',j⟩) = (T c').symm ⟨y,hy⟩ := by funext j; simp [x]
      rw [this,LinearEquiv.apply_symm_apply]
    · intro a _ h
      have : (fun j => x ⟨a,j⟩) = 0 := by funext j; simp [x,h]
      rw [this,map_zero]; rfl
    · simp
  refine ⟨Σ c : s, Fin (r c),inferInstance,fun i => m i.1,.ofBijective S ⟨inj,onto⟩,fun x => ?_,
    fun x => ?_,fun x => ?_⟩
  · change S _ = H (S x)
    rw [Sx,Sx,map_sum]
    exact Finset.sum_congr rfl fun c _ => th c fun j => x ⟨c,j⟩
  · change S _ = E (S x)
    rw [Sx,Sx,map_sum]
    exact Finset.sum_congr rfl fun c _ => te c fun j => x ⟨c,j⟩
  · change S _ = F (S x)
    rw [Sx,Sx,map_sum]
    exact Finset.sum_congr rfl fun c _ => tf c fun j => x ⟨c,j⟩

/-- Step 5. In `V_l` the number `m ≥ 0` is an eigenvalue of `h` exactly if `l ≥ m` and `l - m` is even,
and its multiplicity is `1`. -/
lemma ladderCount (l m : ℕ) : Nat.card {k : Fin (l+1) // (l:ℂ) - 2 * k.val = m} =
    if m ≤ l ∧ Even (l - m) then 1 else 0 := by
  have key (k : ℕ) : (l:ℂ) - 2 * k = m ↔ l = m + 2 * k := by
    rw [sub_eq_iff_eq_add]; exact_mod_cast Iff.rfl
  split
  · next h =>
    obtain ⟨le,j,hj⟩ := h
    have : Unique {k : Fin (l+1) // (l:ℂ) - 2 * k.val = m} :=
      ⟨⟨⟨⟨j,by omega⟩,(key j).mpr (by omega)⟩⟩,fun k => Subtype.ext (Fin.ext (by
        have := (key _).mp k.prop
        change k.val.val = j
        omega))⟩
    exact Nat.card_unique
  · next h =>
    have : IsEmpty {k : Fin (l+1) // (l:ℂ) - 2 * k.val = m} := ⟨fun k => h (by
      have := (key _).mp k.prop
      exact ⟨by omega,k.val.val,by omega⟩)⟩
    exact Nat.card_of_isEmpty

variable {ι : Type*} [Fintype ι] {ρ : Rep ℂ sl2 V}

/-- In a direct sum of `V_{l i}` the eigenvalues of `h` with multiplicities are those of the summands,
and `h` is diagonalisable. -/
lemma sumCount {l : ι → ℕ} (h : Iso (sum fun i => model (l i)) ρ) (μ : ℂ) :
    maxGenEigenspace (ρ Shared.h) μ = eigenspace (ρ Shared.h) μ ∧
      finrank ℂ (eigenspace (ρ Shared.h) μ) =
        ∑ i, Nat.card {k : Fin (l i + 1) // (l i : ℂ) - 2 * k.val = μ} := by
  classical
  obtain ⟨T,hT⟩ := h
  let b := (Pi.basis fun i => Pi.basisFun ℂ (Fin (l i + 1))).map T
  obtain ⟨_,g,c⟩ := diagonal (H := ρ Shared.h) b (fun p => (l p.1 : ℂ) - 2 * p.2.val) (fun p => by
    rw [Module.Basis.map_apply,← hT,← map_smul]
    congr 1
    funext i
    rw [Shared.sum_apply,model,toRep_h,Pi.basis_apply,Pi.basisFun_apply,Pi.smul_apply]
    by_cases e : p.1 = i
    · obtain ⟨j,k⟩ := p
      dsimp only at e
      subst e
      simpa [unitVec] using (Sl2.model (l j)).1 k
    · rw [Pi.single_eq_of_ne' e,map_zero,smul_zero]) μ
  refine ⟨g,c.trans ?_⟩
  rw [← Nat.card_sigma]
  exact Nat.card_congr ⟨fun p => ⟨p.val.1,p.val.2,p.prop⟩,fun p => ⟨⟨p.1,p.2.val⟩,p.2.prop⟩,
    fun _ => rfl,fun _ => rfl⟩

/-- Step 5. The difference of the dimensions counts the `V_m`. -/
lemma difference {l : ι → ℕ} (h : Iso (sum fun i => model (l i)) ρ) (m : ℕ) :
    Nat.card {i // l i = m} + finrank ℂ (eigenspace (ρ Shared.h) (m + 2 : ℂ)) =
      finrank ℂ (eigenspace (ρ Shared.h) (m : ℂ)) := by
  classical
  have e : (m + 2 : ℂ) = (m + 2 : ℕ) := by push_cast; rfl
  rw [(sumCount h _).2,(sumCount h _).2,e,Nat.card_eq_fintype_card,Fintype.card_subtype,
    Finset.card_filter,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ladderCount,ladderCount]
  by_cases a : l i = m
  · simp [a]
  · by_cases b : m + 2 ≤ l i
    · have : Even (l i - m) ↔ Even (l i - (m + 2)) := by
        rw [show l i - m = l i - (m+2) + 2 by omega]
        simp [Nat.even_add]
      simp [a,b,this,(by omega : m ≤ l i)]
    · have : ¬ (m ≤ l i ∧ Even (l i - m)) := by
        rintro ⟨c,j,hj⟩; omega
      simp [a,b,this]

/-- Steps 2 to 4 for a representation. -/
lemma exists_sum (ρ : Rep ℂ sl2 V) :
    ∃ (ι : Type) (_ : Fintype ι) (l : ι → ℕ), Iso (sum fun i => model (l i)) ρ := by
  obtain ⟨ι,fin,l,T,th,te,tf⟩ := decompose (ofRep ρ)
  refine ⟨ι,fin,l,isoOf T (fun v => ?_) (fun v => ?_) fun v => ?_⟩
  · rw [← th]; congr 1; funext i; simp [model]
  · rw [← te]; congr 1; funext i; simp [model]
  · rw [← tf]; congr 1; funext i; simp [model]

/-- The summands of a decomposition into irreducible representations are some `V_{l i}`. -/
lemma summandNumbers {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] {σ : ∀ i, Rep ℂ sl2 (U i)} {ρ : Rep ℂ sl2 V} (ir : ∀ i, Irreducible (σ i))
    (iso : Iso (sum σ) ρ) :
    ∃ l : ι → ℕ, (∀ i, Iso (model (l i)) (σ i)) ∧ Iso (sum fun i => model (l i)) ρ := by
  classical
  have fin (i) : FiniteDimensional ℂ (U i) := by
    obtain ⟨T,_⟩ := iso
    exact .of_injective (T.toLinearMap.comp (LinearMap.single ℂ U i))
      (T.injective.comp (Pi.single_injective i))
  choose l hl using fun i => irreducibleIso (ir i)
  exact ⟨l,hl,(sumIso hl).trans iso⟩

/-- ring.lie.sl2-reducible.proof. Let `ρ` be a representation of `sl₂(ℂ)` on a space `V` of finite
dimension (which may be `0`). Then `V` is the direct sum of finitely many irreducible representations
`V_{l i}`. If `V` is written in any way as a direct sum of finitely many irreducible representations,
then for every `m ≥ 0` the number of the summands isomorphic to `V_m`, added to the dimension of the
eigenspace of `h` for `m + 2`, is the dimension of the eigenspace of `h` for `m`. -/
theorem reducible.{v,w} (ρ : Rep ℂ sl2 V) :
    (∀ m, Irreducible (model m)) ∧
    (∃ (ι : Type) (_ : Fintype ι) (l : ι → ℕ), Iso (sum fun i => model (l i)) ρ) ∧
    ∀ (ι : Type v) [Fintype ι] (U : ι → Type w) [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
      (σ : ∀ i, Rep ℂ sl2 (U i)), (∀ i, Irreducible (σ i)) → Iso (sum σ) ρ → ∀ m : ℕ,
        Nat.card {i // Iso (σ i) (model m)} + finrank ℂ (eigenspace (ρ Shared.h) (m + 2 : ℂ)) =
          finrank ℂ (eigenspace (ρ Shared.h) (m : ℂ)) := by
  refine ⟨modelIrreducible,exists_sum ρ,?_⟩
  intro ι _ U _ _ σ ir iso m
  obtain ⟨l,hl,iso'⟩ := summandNumbers ir iso
  rw [← difference iso' m]
  congr 1
  refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ?_)
  exact ⟨fun h => modelIso.mp ((hl i).trans h),fun h => h ▸ (hl i).symm⟩

/-- A representation is determined by the eigenvalues of `h`: if a family of numbers `l'` has the counts
that belong to `ρ`, then `ρ` is the direct sum of the `V_{l' j}`. -/
theorem determined {κ : Type*} [Fintype κ] (ρ : Rep ℂ sl2 V) (l' : κ → ℕ)
    (count : ∀ m : ℕ, Nat.card {j // l' j = m} + finrank ℂ (eigenspace (ρ Shared.h) (m + 2 : ℂ)) =
      finrank ℂ (eigenspace (ρ Shared.h) (m : ℂ))) : Iso ρ (sum fun j => model (l' j)) := by
  obtain ⟨ι,_,l,h⟩ := exists_sum ρ
  obtain ⟨e,he⟩ := reorder l l' fun m => Nat.add_right_cancel ((difference h m).trans (count m).symm)
  obtain rfl : (fun i => l' (e i)) = l := funext he
  exact h.symm.trans (sumReindex (fun j => model (l' j)) e)

end Arche.Lessons.LieAlgebras.Reducible
