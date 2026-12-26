import Mathlib
import Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy

namespace Arche.Lessons.Astra.SeriesFittingLemma1.Linear

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy
open Module LinearMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable (T : Module.End F V)

def Stable (n : ℕ) : Prop := ∀ m ≥ n, range (T^m) = range (T^n) ∧ ker (T^m) = ker (T^n)

def Parts (n : ℕ) : Prop :=
  IsCompl (range (T^n)) (ker (T^n)) ∧
  (∃ e : range (T^n) ≃ₗ[F] range (T^n), ∀ x, (e x).val = T x.val) ∧
  ∃ h : ∀ x ∈ ker (T^n), T x ∈ ker (T^n), (T.restrict h)^n = 0

def Claim : Prop :=
  (∃ n ≤ finrank F V, Stable T n) ∧
  (∀ n, Stable T n → Parts T n) ∧ Parts T (finrank F V)

omit [FiniteDimensional F V] in
lemma package (bound : ∃ n ≤ finrank F V, Stable T n)
    (parts : ∀ n, Stable T n → Parts T n) : Claim T := by
  refine ⟨bound,parts,parts _ ?_⟩
  obtain ⟨k,hk,h⟩ := bound
  intro m hm
  exact ⟨(h m (hk.trans hm)).1.trans (h _ hk).1.symm,
    (h m (hk.trans hm)).2.trans (h _ hk).2.symm⟩

omit [FiniteDimensional F V] in
lemma ranges : Antitone (fun k : ℕ => range (T^k)) := by
  refine antitone_nat_of_succ_le fun k => ?_
  rw [pow_succ]
  exact range_comp_le_range T (T^k)

omit [FiniteDimensional F V] in
lemma nil (n : ℕ) (h : ∀ x ∈ ker (T^n), T x ∈ ker (T^n)) : (T.restrict h)^n = 0 := by
  have e (x : ker (T^n)) (k : ℕ) : (((T.restrict h)^k) x).val = (T^k) x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ',pow_succ']
      exact congrArg T ih
  exact LinearMap.ext fun x => Subtype.ext ((e x n).trans (mem_ker.mp x.property))

lemma rankBound : ∃ n ≤ finrank F V, Stable T n := by
  let r := fun i : ℕ => finrank F (range (T^i))
  have stop : ∃ n ≤ finrank F V, r (n+1) = r n := by
    by_contra! h
    have falls (i : ℕ) (hi : i ≤ finrank F V + 1) : r i + i ≤ finrank F V := by
      induction i with
      | zero => exact Submodule.finrank_le _
      | succ i ih =>
        have drop : r (i+1) < r i :=
          lt_of_le_of_ne (Submodule.finrank_mono (ranges T (Nat.le_succ i))) (h i (by omega))
        specialize ih (by omega)
        omega
    have := falls _ le_rfl
    omega
  obtain ⟨n,hn,e⟩ := stop
  have step := Submodule.eq_of_le_of_finrank_eq (ranges T (Nat.le_succ n)) e
  have stable (m : ℕ) (h : n ≤ m) : range (T^m) = range (T^n) := by
    induction h with
    | refl => rfl
    | @step m _ ih =>
      calc
        range (T^(m+1)) = (range (T^m)).map T := by rw [pow_succ']; exact range_comp _ _
        _ = (range (T^n)).map T := by rw [ih]
        _ = range (T^(n+1)) := by rw [pow_succ']; exact (range_comp _ _).symm
        _ = _ := step
  refine ⟨n,hn,fun m hm => ⟨stable m hm,?_⟩⟩
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [add_comm,pow_add]
    intro x hx
    change (T^k) ((T^n) x) = 0
    rw [mem_ker.mp hx,map_zero]
  · have a := finrank_range_add_finrank_ker (T^m)
    have b := finrank_range_add_finrank_ker (T^n)
    rw [stable m hm] at a
    omega

lemma bijRange (n k : ℕ) (h : Stable T n) :
    ∃ e : range (T^n) ≃ₗ[F] range (T^n), ∀ x, (e x).val = (T^k) x.val := by
  have e : (range (T^n)).map (T^k) = range (T^n) := by
    rw [← range_comp]
    exact (show range (T^k*T^n) = _ by rw [← pow_add]; exact (h _ (Nat.le_add_left ..)).1)
  have maps : ∀ x ∈ range (T^n), (T^k) x ∈ range (T^n) :=
    fun x hx => e ▸ (show (T^k) x ∈ (range (T^n)).map (T^k) from ⟨x,hx,rfl⟩)
  have sur : Function.Surjective ((T^k).restrict maps) := by
    intro y
    obtain ⟨x,hx,hxy⟩ := (show y.val ∈ (range (T^n)).map (T^k) by rw [e]; exact y.property)
    exact ⟨⟨x,hx⟩,Subtype.ext hxy⟩
  exact ⟨LinearEquiv.ofBijective _ ⟨injective_iff_surjective.mpr sur,sur⟩,fun _ => rfl⟩

theorem ranksOfPowersStabilise : Claim T := by
  apply package T (rankBound T)
  intro n h
  obtain ⟨e,he⟩ := bijRange T n n h
  have dis : Disjoint (range (T^n)) (ker (T^n)) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hk
    have eq : e ⟨x,hx⟩ = e 0 := by
      rw [map_zero]
      exact Subtype.ext ((he _).trans (mem_ker.mp hk))
    exact congrArg Subtype.val (e.injective eq)
  have sup := Submodule.finrank_sup_add_finrank_inf_eq (range (T^n)) (ker (T^n))
  rw [dis.eq_bot,finrank_range_add_finrank_ker] at sup
  have full : range (T^n) ⊔ ker (T^n) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa using sup)
  have m : ∀ x ∈ ker (T^n), T x ∈ ker (T^n) := by
    intro x hx
    have a := (h _ (Nat.le_succ n)).2
    rw [← a,pow_succ] at hx
    exact hx
  simpa [Parts] using (show IsCompl (range (T^n)) (ker (T^n)) ∧
    (∃ e : range (T^n) ≃ₗ[F] range (T^n), ∀ x, (e x).val = (T^1) x.val) ∧
    (∃ h : ∀ x ∈ ker (T^n), T x ∈ ker (T^n), (T.restrict h)^n = 0) from
    ⟨⟨dis,codisjoint_iff.mpr full⟩,bijRange T n 1 h,m,nil T n m⟩)

lemma kernelBound : ∃ n ≤ finrank F V, Stable T n := by
  obtain ⟨k,hk,eq⟩ := Module.End.exists_ker_pow_eq_ker_pow_succ T
  refine ⟨k,hk,fun m hm => ?_⟩
  have ke : ker (T^m) = ker (T^k) := by
    simpa [Nat.add_sub_of_le hm] using (Module.End.ker_pow_constant eq (m-k)).symm
  refine ⟨Submodule.eq_of_le_of_finrank_eq (ranges T hm) ?_,ke⟩
  have a := finrank_range_add_finrank_ker (T^m)
  rw [ke] at a
  exact Nat.add_right_cancel (a.trans (finrank_range_add_finrank_ker (T^k)).symm)

def scalars (F V : Type*) [Field F] [AddCommGroup V] [Module F V] (c : F) :
    Multiplicative V →* Multiplicative V :=
  (c • AddMonoidHom.id V).toMultiplicative

def space {H : Subgroup (Multiplicative V)} (h : Admissible (scalars F V) H) : Submodule F V where
  carrier := {x | Multiplicative.ofAdd x ∈ H}
  add_mem' := fun hx hy => H.mul_mem hx hy
  zero_mem' := H.one_mem
  smul_mem' := fun c x hx => h c _ hx

lemma conditions (F V : Type*) [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] :
    MaxOn (Multiplicative V) (fun H => H.Normal ∧ Admissible (scalars F V) H) ∧
    MinOn (Multiplicative V) (fun H => H.Normal ∧ Admissible (scalars F V) H) := by
  constructor
  · intro H h m
    let f : ℕ →o Submodule F V := ⟨fun i => space (h i).2,fun _ _ e _ hx => m e hx⟩
    obtain ⟨n,hn⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian F V) f
    exact ⟨n,fun i hi => Subgroup.ext fun x =>
      show x.toAdd ∈ f i ↔ x.toAdd ∈ f n by rw [hn i hi]⟩
  · intro H h m
    let f : ℕ →o (Submodule F V)ᵒᵈ := ⟨fun i => space (h i).2,fun _ _ e _ hx => m e hx⟩
    obtain ⟨n,hn⟩ := IsArtinian.monotone_stabilizes f
    refine ⟨n,fun i hi => Subgroup.ext fun x => ?_⟩
    change x.toAdd ∈ (f i : Submodule F V) ↔ x.toAdd ∈ (f n : Submodule F V)
    rw [hn i hi]

def hom := T.toAddMonoidHom.toMultiplicative

omit [FiniteDimensional F V] in
lemma iterEq (n : ℕ) (x : V) :
    iter (hom T) n (.ofAdd x) = .ofAdd ((T^n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ']
    exact congrArg (hom T) ih

omit [FiniteDimensional F V] in
lemma kerEq (n : ℕ) (x : V) :
    Multiplicative.ofAdd x ∈ (iter (hom T) n).ker ↔ x ∈ ker (T^n) := by
  rw [MonoidHom.mem_ker,iterEq,mem_ker]
  rfl

omit [FiniteDimensional F V] in
lemma rangeEq (n : ℕ) (x : V) :
    Multiplicative.ofAdd x ∈ (iter (hom T) n).range ↔ x ∈ range (T^n) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y.toAdd,congrArg Multiplicative.toAdd ((iterEq T n y.toAdd).symm.trans hy)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨_,iterEq T n y⟩
