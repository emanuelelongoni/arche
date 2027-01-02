import Mathlib

open scoped DirectSum
namespace Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Sequences
noncomputable section

open Filter
abbrev P := ℕ → ℤ

def CyclicSum : Prop :=
  ∃ (ι : Type) (A : ι → Type) (_ : ∀ i, AddCommGroup (A i)),
    (∀ i, IsAddCyclic (A i)) ∧ Nonempty (P ≃+ ⨁ i, A i)

theorem freeOfSum : CyclicSum → Module.Free ℤ P := by
  classical
  rintro ⟨ι,A,grp,cyc,⟨e⟩⟩
  have : ∀ i, Module.Free ℤ (A i) := by
    intro i
    let f := e.symm.toAddMonoidHom.comp (DirectSum.of A i)
    have hi : Function.Injective f := e.symm.injective.comp (DirectSum.of_injective i)
    have : Module.IsTorsionFree ℤ (A i) := hi.moduleIsTorsionFree f (map_zsmul f)
    obtain ⟨x,h⟩ := (cyc i).exists_zsmul_surjective
    have : Module.Finite ℤ (A i) :=
      Module.Finite.of_surjective (LinearMap.toSpanSingleton ℤ (A i) x) h
    exact Module.free_of_finite_type_torsion_free'
  exact Module.Free.of_equiv e.symm.toIntLinearEquiv

def incl : (ℕ →₀ ℤ) →ₗ[ℤ] P where
  toFun f := f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def finiteSeq := incl.range

theorem finite_iff (x : P) : x ∈ finiteSeq ↔ ∀ᶠ n in atTop, x n = 0 := by
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
  constructor
  · rintro ⟨f,rfl⟩
    exact f.support.finite_toSet.subset fun n hn => Finsupp.mem_support_iff.mpr (show f n ≠ 0 from hn)
  · intro h
    exact ⟨Finsupp.ofSupportFinite x h,rfl⟩

def finEquiv : (ℕ →₀ ℤ) ≃ₗ[ℤ] finiteSeq := LinearEquiv.ofInjective incl (fun _ _ h => Finsupp.ext (congrFun h))

theorem standard : ∃ b : Module.Basis ℕ ℤ finiteSeq, ∀ i n, (b i).val n = if i = n then 1 else 0 := by
  refine ⟨Finsupp.basisSingleOne.map finEquiv,fun i n => ?_⟩
  rw [Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
  change Finsupp.single i (1:ℤ) n = _
  simp [Finsupp.single_apply,eq_comm]

instance : Countable finiteSeq := finEquiv.surjective.countable

def binary (w : P) (s : Set ℕ) : P := fun n => by classical exact if n ∈ s then w n else 0

lemma inject (w : P) (hw : ∀ n, w n ≠ 0) : Function.Injective (binary w) := by
  intro s t h
  ext i
  have e := congrFun h i
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [binary,a,b,hw i,(hw i).symm] at e ⊢

local instance : Uncountable (Set ℕ) :=
  ⟨fun ⟨f,h⟩ => Function.cantor_injective f h⟩

theorem uncountableP : Uncountable P :=
  (inject (fun _ => 1) (fun _ => one_ne_zero)).uncountable

def S : Submodule ℤ P where
  carrier := {x | ∀ k : ℕ, ∀ᶠ n in atTop, (2:ℤ)^k ∣ x n}
  zero_mem' _ := Eventually.of_forall fun _ => dvd_zero _
  add_mem' hx hy k := (hx k).mp ((hy k).mono (fun _ b a => dvd_add a b))
  smul_mem' c _ h k := (h k).mono (fun _ a => dvd_mul_of_dvd_right a c)

lemma contained : finiteSeq ≤ S := by
  intro x hx k
  filter_upwards [(finite_iff x).mp hx] with n hn
  rw [hn]
  exact dvd_zero _

theorem many : Uncountable S := by
  let w : P := fun n => 2^n
  have h (s : Set ℕ) : binary w s ∈ S := by
    intro k
    filter_upwards [eventually_ge_atTop k] with n hn
    unfold binary
    split
    · exact pow_dvd_pow _ hn
    · exact dvd_zero _
  let f : Set ℕ → S := fun s => ⟨_, h s⟩
  have hi : Function.Injective f := fun _ _ e =>
    inject w (fun _ => pow_ne_zero _ (by decide)) (congrArg Subtype.val e)
  exact hi.uncountable

def embed : finiteSeq →ₗ[ℤ] S := Submodule.inclusion contained

lemma splitTwo (x : S) : ∃ (s : finiteSeq) (y : S), x = embed s + (2:ℤ) • y := by
  let y : P := fun n => x.val n / 2
  have hy : y ∈ S := by
    intro k
    filter_upwards [x.property (k+1)] with n hn
    apply Int.dvd_ediv_of_mul_dvd
    rwa [← pow_succ']
  have hs : x.val - (2:ℤ) • y ∈ finiteSeq := by
    apply (finite_iff _).mpr
    filter_upwards [x.property 1] with n hn
    rw [pow_one] at hn
    exact sub_eq_zero.mpr (Int.mul_ediv_cancel' hn).symm
  exact ⟨⟨_,hs⟩,⟨_,hy⟩,Subtype.ext (sub_add_cancel _ _).symm⟩

def twice := LinearMap.range ((2:ℤ) • LinearMap.id : S →ₗ[ℤ] S)

theorem few : Countable (S ⧸ twice) := by
  have hs : Function.Surjective (fun s => twice.mkQ (embed s)) := by
    intro q
    obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective twice q
    obtain ⟨s,y,rfl⟩ := splitTwo x
    refine ⟨s, Eq.symm ((Submodule.Quotient.eq twice).mpr ?_)⟩
    exact ⟨y,(add_sub_cancel_left _ _).symm⟩
  exact hs.countable

theorem nonfreeS : ¬ Module.Free ℤ S := by
  intro h
  let b := Module.Free.chooseBasis ℤ S
  have hi : Function.Injective (fun i => twice.mkQ (b i)) := by
    intro i j e
    by_contra hne
    obtain ⟨y,hy⟩ := (Submodule.Quotient.eq twice).mp e
    change (2:ℤ) • y = b i - b j at hy
    have he := congrArg (fun z => b.repr z i) hy
    simp [hne] at he
    omega
  have := few
  have := hi.countable
  have := many
  exact not_countable b.repr.injective.countable

/-- In the basis coordinates, restriction to the complement of a countable
part of the basis realizes the free quotient by its span. -/
lemma project {ι : Type} (b : Module.Basis ι ℤ P) :
    ∃ (s : Set ι) (q : P →ₗ[ℤ] (s →₀ ℤ)), Function.Surjective q ∧
      finiteSeq ≤ q.ker ∧ Countable q.ker := by
  classical
  let c : Set ι := ⋃ x : finiteSeq, ↑(b.repr x.val).support
  have hc : c.Countable := Set.countable_iUnion fun _ => Finset.countable_toSet _
  let q : P →ₗ[ℤ] (↑(cᶜ : Set ι) →₀ ℤ) := (Finsupp.lsubtypeDomain cᶜ).comp b.repr.toLinearMap
  refine ⟨cᶜ,q,?_,?_,?_⟩
  · intro f
    refine ⟨b.repr.symm f.extendDomain,?_⟩
    change Finsupp.subtypeDomain (· ∈ cᶜ) (b.repr _) = _
    rw [LinearEquiv.apply_symm_apply,Finsupp.subtypeDomain_extendDomain]
  · intro x hx
    apply LinearMap.mem_ker.mpr
    ext i
    change b.repr x i.val = 0
    by_contra hn
    exact i.property (Set.mem_iUnion.mpr ⟨⟨x,hx⟩,Finsupp.mem_support_iff.mpr hn⟩)
  · let t : q.ker → (c →₀ ℤ) := fun x => (b.repr x.val).subtypeDomain (· ∈ c)
    have ht : Function.Injective t := by
      intro x y e
      apply Subtype.ext
      apply b.repr.injective
      ext i
      by_cases hi : i ∈ c
      · exact DFunLike.congr_fun e ⟨i,hi⟩
      · have hz (z : q.ker) : b.repr z.val i = 0 :=
          DFunLike.congr_fun (LinearMap.mem_ker.mp z.property) ⟨i,hi⟩
        exact (hz x).trans (hz y).symm
    have : Countable c := hc
    exact ht.countable

def Conclusion := ¬ Module.Free ℤ P ∧ ¬ CyclicSum

lemma conclude (h : ¬ Module.Free ℤ P) : Conclusion := ⟨h,fun t => h (freeOfSum t)⟩

/-- The deduction in the reading, with its explicit subgroup hypothesis. -/
theorem viaSubgroup (factII : ∀ (A : Type) [AddCommGroup A] [Module.Free ℤ A],
    ∀ H : Submodule ℤ A, Module.Free ℤ H) : Conclusion :=
  conclude fun _ => nonfreeS (factII P S)

/-- Unconditional alternative for the last deduction, still using S = Σ + 2S. -/
lemma viaTwo : Conclusion := by
  apply conclude
  intro h
  obtain ⟨s,q,_,hfin,hcount⟩ := project (Module.Free.chooseBasis ℤ P)
  have dvd (n : ℕ) (x : S) (i : s) : (2:ℤ)^n ∣ q x.val i := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      obtain ⟨a,y,hxy⟩ := splitTwo x
      have he : x.val = a.val + (2:ℤ) • y.val := congrArg Subtype.val hxy
      rw [he,map_add,map_smul,LinearMap.mem_ker.mp (hfin a.property),zero_add,
        smul_apply,smul_eq_mul,pow_succ']
      exact mul_dvd_mul_left _ (ih y)
  have sub : S ≤ q.ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    ext i
    change q x i = 0
    by_contra hn
    have hl := Int.natAbs_le_of_dvd_ne_zero (dvd (q x i).natAbs ⟨x,hx⟩ i) hn
    simp only [Int.natAbs_pow] at hl
    exact (Nat.not_le_of_lt Nat.lt_two_pow_self) hl
  have := many
  exact not_countable (Submodule.inclusion_injective sub).countable

theorem countModuloTwo :
    ((∃ b : Module.Basis ℕ ℤ finiteSeq, ∀ i n, (b i).val n = if i = n then 1 else 0) ∧
      Countable finiteSeq ∧ Uncountable P) ∧
    (finiteSeq ≤ S ∧ Uncountable S ∧
      (∀ x : S, ∃ (s : finiteSeq) (y : S), x = embed s + (2:ℤ) • y) ∧
      Countable (S ⧸ twice) ∧ ¬ Module.Free ℤ S) ∧
    Conclusion :=
  ⟨⟨standard,inferInstance,uncountableP⟩,⟨contained,many,splitTwo,few,nonfreeS⟩,viaTwo⟩

theorem divisibleElementModuloACountableSummand : Conclusion := by
  apply conclude
  intro h
  obtain ⟨s,q,_,hfin,hcount⟩ := project (Module.Free.chooseBasis ℤ P)
  let w : P := fun n => n.factorial
  have outside : ∃ t, q (binary w t) ≠ 0 := by
    by_contra! h0
    let f : Set ℕ → q.ker := fun t => ⟨_,LinearMap.mem_ker.mpr (h0 t)⟩
    have hi : Function.Injective f := fun _ _ e =>
      inject w (fun n => by unfold w; exact_mod_cast n.factorial_ne_zero) (congrArg Subtype.val e)
    exact not_countable hi.countable
  obtain ⟨t,ht⟩ := outside
  let x := binary w t
  have dvd (n : ℕ) (hn : 0 < n) (i : s) : (n:ℤ) ∣ q x i := by
    let y : P := fun j => x j / n
    have he : x - (n:ℤ) • y ∈ finiteSeq := by
      apply (finite_iff _).mpr
      filter_upwards [eventually_ge_atTop n] with j hj
      have hd : (n:ℤ) ∣ x j := by
        unfold x binary
        split
        · unfold w
          exact_mod_cast Nat.dvd_factorial hn hj
        · exact dvd_zero _
      exact sub_eq_zero.mpr (Int.mul_ediv_cancel' hd).symm
    have heq := LinearMap.mem_ker.mp (hfin he)
    rw [map_sub,map_smul,sub_eq_zero] at heq
    rw [heq,smul_apply,smul_eq_mul]
    exact dvd_mul_right _ _
  apply ht
  ext i
  change q x i = 0
  by_contra hn
  have hl := Int.natAbs_le_of_dvd_ne_zero (dvd ((q x i).natAbs+1) (by omega) i) hn
  rw [Int.natAbs_natCast] at hl
  omega

end
end Arche.Lessons.Astra.AbelianNotSumsOfCyclics1.Sequences
