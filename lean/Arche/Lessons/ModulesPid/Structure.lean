import Mathlib

open Module Submodule Set
namespace Arche.Lessons.ModulesPid.Structure
variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

open Submodule.IsPrincipal
variable {X : Type*} [AddCommGroup X] [Module R X]

private theorem pivot {n : ℕ} (b : Basis (Fin n) R M) (N : Submodule R M) (hn : N ≠ ⊥) :
    ∃ (f : M →ₗ[R] R) (a : R) (y : M), a ≠ 0 ∧ f y = 1 ∧ a • y ∈ N ∧
      (∀ z ∈ N, a ∣ f z) ∧ (∀ g : M →ₗ[R] R, g y = 1 → ∀ z ∈ N, a ∣ g z) := by
  -- Step 1. Maximise the image ideal by ACC.
  obtain ⟨I, ⟨f,rfl⟩, hm⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) (Set.range fun g : M →ₗ[R] R => N.map g)
    ⟨_, ⟨0,rfl⟩⟩
  have maximal (g : M →ₗ[R] R) : ¬ N.map f < N.map g := hm _ ⟨g,rfl⟩
  let a := generator (N.map f)
  have ha : a ≠ 0 := fun h => hn (eq_bot_of_generator_maximal_map_eq_zero b maximal h)
  obtain ⟨x,hx,hfx⟩ := (show a ∈ N.map f from generator_mem _)
  have force (g : M →ₗ[R] R) (h : a ∈ N.map g) : N.map g = N.map f := by
    have le : N.map f ≤ N.map g := by
      nth_rw 1 [← span_singleton_generator (N.map f)]
      exact (span_singleton_le_iff_mem _ _).mpr h
    exact (le.eq_of_not_lt (maximal g)).symm
  -- Step 2. A Bezout combination detecting the two-generated ideal.
  have dvd (g : M →ₗ[R] R) : a ∣ g x := by
    let J := span R {a, g x}
    obtain ⟨u,z,hz,he⟩ := mem_span_insert.mp (generator_mem (span R {a,g x}))
    obtain ⟨v,rfl⟩ := mem_span_singleton.mp hz
    let l := u • f + v • g
    have d : generator J ∈ N.map l := by
      refine ⟨x,hx,?_⟩
      change u • f x + v • g x = _
      rw [hfx]
      exact he.symm
    have sub : J ≤ N.map l := by
      rw [← span_singleton_generator J]
      exact (span_singleton_le_iff_mem _ _).mpr d
    rw [force l (sub (subset_span (by simp : a ∈ ({a,g x} : Set R))))] at sub
    exact (mem_iff_generator_dvd (N.map f)).mp (sub (subset_span (by simp)))
  choose c hc using fun i => dvd (b.coord i)
  let y := ∑ i, c i • b i
  have hy : a • y = x := by
    unfold y
    rw [Finset.smul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [← mul_smul, ← hc]; rfl).trans (b.sum_repr x)
  have fy : f y = 1 := by
    apply mul_left_cancel₀ ha
    change a • f y = _
    rw [← map_smul, hy, hfx, mul_one]
  refine ⟨f,a,y,ha,fy,hy.symm ▸ hx,fun z hz =>
    (mem_iff_generator_dvd (N.map f)).mp ⟨z,hz,rfl⟩,?_⟩
  intro g hg z hz
  have eq := force g ⟨a • y, by rwa [hy], by simp [hg]⟩
  apply (mem_iff_generator_dvd (N.map f)).mp
  rw [← eq]
  exact ⟨z,hz,rfl⟩

omit [IsPrincipalIdealRing R] in
private theorem extendBasis {n : ℕ} (f : M →ₗ[R] R) (y : M) (hy : f y ≠ 0)
    (div : ∀ z, f y ∣ f z) (b : Basis (Fin n) R (LinearMap.ker f)) :
    ∃ B : Basis (Fin (n+1)) R M, B 0 = y ∧ ∀ i, B i.succ = (b i).val := by
  have li (c : R) (x : M) (hx : x ∈ LinearMap.ker f) (h : c • y + x = 0) : c = 0 := by
    simpa [LinearMap.mem_ker.mp hx,hy] using congrArg f h
  have sp (x : M) : ∃ c : R, x + c • y ∈ LinearMap.ker f := by
    obtain ⟨r,hr⟩ := div x
    exact ⟨-r, by simp [hr,mul_comm]⟩
  exact ⟨Basis.mkFinCons y b li sp, by simp, by simp⟩

-- Local proof of the cited Smith lemma so this file needs only Mathlib.
private theorem adapted {n : ℕ} (b : Basis (Fin n) R M) (L : X →ₗ[R] M) (inj : Function.Injective L) :
    ∃ (r : ℕ) (h : r ≤ n) (B : Basis (Fin n) R M) (C : Basis (Fin r) R X)
      (d : Fin r → R), (∀ i, d i ≠ 0) ∧ (∀ i j, i ≤ j → d i ∣ d j) ∧
        ∀ i, L (C i) = d i • B (Fin.castLE h i) := by
  induction n using Nat.strong_induction_on generalizing M X with
  | ind n ih =>
    by_cases zero : LinearMap.range L = ⊥
    · have hL := LinearMap.range_eq_bot.mp zero
      let : Subsingleton X := ⟨fun x y => inj (by simp [hL])⟩
      exact ⟨0,Nat.zero_le _,b,Basis.empty _,Fin.elim0,by simp,by simp,by simp⟩
    obtain ⟨f,a,y,ha,fy,⟨x,hx⟩,div,force⟩ := pivot b _ zero
    -- Step 3. Split both modules along y and its scaled preimage.
    let p := f.comp L
    have px : p x = a := by simp [p,hx,fy]
    have extY := fun {k} (D : Basis (Fin k) R (LinearMap.ker f)) =>
      extendBasis f y (by simp [fy]) (by simp [fy]) D
    have extX := fun {k} (D : Basis (Fin k) R (LinearMap.ker p)) =>
      extendBasis p x (by rwa [px]) (fun z => by rw [px]; exact div _ ⟨z,rfl⟩) D
    let T : LinearMap.ker p →ₗ[R] LinearMap.ker f :=
      (L.comp (LinearMap.ker p).subtype).codRestrict _ (fun z => z.property)
    have ti : Function.Injective T := fun _ _ e => Subtype.ext (inj (congrArg Subtype.val e))
    -- Step 4. Induct in the kernel.
    obtain ⟨k,⟨D⟩⟩ := Submodule.nonempty_basis_of_pid b (LinearMap.ker f)
    obtain ⟨E,_,_⟩ := extY D
    have nk : n = k + 1 := by
      simpa using (finrank_eq_card_basis b).symm.trans (finrank_eq_card_basis E)
    obtain ⟨r,h,B,C,d,ne,chain,diag⟩ := ih k (by omega) D T ti
    subst n
    obtain ⟨U,u0,us⟩ := extY B
    obtain ⟨V,v0,vs⟩ := extX C
    have first (i : Fin r) : a ∣ d i := by
      let g := U.coord 0 + U.coord (Fin.castLE h i).succ
      have gy : g y = 1 := by simp [g, ← u0, Basis.coord_apply]
      have hd : L (C i).val = d i • U (Fin.castLE h i).succ := by
        rw [us]
        exact congrArg Subtype.val (diag i)
      have dg := force g gy _ ⟨(C i).val,rfl⟩
      rw [hd, map_smul] at dg
      simpa [g, Basis.coord_apply] using dg
    refine ⟨r+1,Nat.succ_le_succ h,U,V,Fin.cons a d,?_,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact ha
      | succ i => simpa using ne i
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp [first]
      exact chain _ _
    · intro i
      cases i using Fin.cases with
      | zero => simpa [v0,u0] using hx
      | succ i =>
        rw [vs, Fin.cons_succ]
        change L _ = d i • U (Fin.castLE h i).succ
        rw [us]
        exact congrArg Subtype.val (diag i)

variable {n : ℕ}

-- Zero relations encode free copies. Unit relations will be removed.
def Presents (M : Type*) [AddCommGroup M] [Module R M] (a : Fin n → R) : Prop :=
  ∃ f : (Fin n → R) →ₗ[R] M, Function.Surjective f ∧ ∀ x, f x = 0 ↔ ∀ i, a i ∣ x i

def Chain (a : Fin n → R) := ∀ i j, i ≤ j → a i ∣ a j

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma cyclicProduct {a : Fin n → R} (h : Presents M a) :
    Nonempty (M ≃ₗ[R] (∀ i, R ⧸ Ideal.span {a i})) := by
  obtain ⟨f,sur,ker⟩ := h
  have eq : LinearMap.ker f = Submodule.pi Set.univ (fun i => Ideal.span {a i}) := by
    ext x
    simp [ker,Submodule.mem_pi,Ideal.mem_span_singleton]
  exact ⟨(f.quotKerEquivOfSurjective sur).symm.trans
    ((Submodule.quotEquivOfEq _ _ eq).trans (Submodule.quotientPi _))⟩

private theorem rawSmith [Module.Finite R M] : ∃ (n : ℕ) (a : Fin n → R), Chain a ∧ Presents M a := by
  obtain ⟨n,f,sur⟩ := Module.Finite.exists_fin' R M
  obtain ⟨r,h,B,C,d,_,chain,diag⟩ := adapted (Pi.basisFun R (Fin n)) (LinearMap.ker f).subtype
    (LinearMap.ker f).subtype_injective
  let a (i : Fin n) := if hi : i.val < r then d ⟨_,hi⟩ else 0
  have extend (i : Fin r) : a (Fin.castLE h i) = d i := by simp [a]
  have ch : Chain a := by
    intro i j ij
    by_cases hj : j.val < r
    · have hi : i.val < r := Nat.lt_of_le_of_lt ij hj
      simp only [a,hi,hj,dite_true]
      exact chain ⟨_,hi⟩ ⟨_,hj⟩ ij
    simp [a,hj]
  refine ⟨n,a,ch,f.comp B.equivFun.symm.toLinearMap,sur.comp B.equivFun.symm.surjective,?_⟩
  intro x
  change f (B.equivFun.symm x) = 0 ↔ _
  constructor
  · intro hx i
    let z : LinearMap.ker f := ⟨_,hx⟩
    have mem (j : Fin r) : a i ∣ B.equivFun (C j).val i := by
      rw [show (C j).val = _ from diag j]
      by_cases eq : Fin.castLE h j = i
      · subst i
        simp [extend]
      simp [Ne.symm eq]
    have eq : x = B.equivFun ((LinearMap.ker f).subtype (∑ j, C.repr z j • C j)) := by
      rw [C.sum_repr]
      exact (B.equivFun.apply_symm_apply x).symm
    rw [eq,map_sum,map_sum,Finset.sum_apply]
    apply Finset.dvd_sum
    intro j _
    rw [map_smul,map_smul,Pi.smul_apply]
    exact dvd_mul_of_dvd_right (mem j) _
  · intro hx
    rw [Basis.equivFun_symm_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨c,hc⟩ := hx i
    by_cases hi : i.val < r
    · let j : Fin r := ⟨_,hi⟩
      have eq : f (a i • B i) = 0 := by
        rw [show a i = d j by simp [a,hi,j]]
        exact (diag j) ▸ (C j).property
      rw [hc,mul_comm,mul_smul,map_smul,eq,smul_zero]
    simp [hc,a,hi]

def Standard (M : Type*) [AddCommGroup M] [Module R M] (a : Fin n → R) :=
  Chain a ∧ (∀ i, ¬IsUnit (a i)) ∧ Presents M a

/-- mod.pid.structure.proof-by-smith, step 1. Delete the unit coordinates. -/
theorem bySmith [Module.Finite R M] : ∃ (k : ℕ) (d : Fin k → R), Standard M d := by
  classical
  obtain ⟨n,a,ch,f,sur,ker⟩ := rawSmith (R := R) (M := M)
  let s := Finset.univ.filter fun i => ¬IsUnit (a i)
  let e := s.orderIsoOfFin rfl
  let d (j : Fin s.card) := a (e j)
  let g : (Fin s.card → R) →ₗ[R] (Fin n → R) := LinearMap.pi fun i =>
    if h : i ∈ s then LinearMap.proj (e.symm ⟨i,h⟩) else 0
  have get (x) (i) : g x (e i) = x i := by simp [g,(e i).property]
  have drop (x) (i) (hi : i ∉ s) : g x i = 0 := by simp [g,hi]
  refine ⟨s.card,d,fun i j h => ch _ _ (e.monotone h),fun i =>
    (Finset.mem_filter.mp (e i).property).2,f.comp g,?_,?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := sur y
    refine ⟨fun i => z (e i),?_⟩
    rw [LinearMap.comp_apply,← sub_eq_zero,← map_sub,ker]
    intro i
    by_cases h : i ∈ s
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,h⟩
      rw [Pi.sub_apply,← show (e j).val = i from congrArg Subtype.val hj,get,sub_self]
      exact dvd_zero _
    exact (show IsUnit (a i) by simpa [s] using h).dvd
  · intro x
    rw [LinearMap.comp_apply,ker]
    constructor
    · intro h i
      simpa only [get] using h (e i)
    intro h i
    by_cases hi : i ∈ s
    · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      rw [← show (e j).val = i from congrArg Subtype.val hj,get]
      exact h j
    rw [drop x i hi]
    exact dvd_zero _

-- The j-th layer of one cyclic coordinate, including a = 0.
private lemma scalarLayer {p : R} (hp : Prime p) (j : ℕ) (a x : R) :
    (∃ y, a ∣ p^j * x - p^(j+1) * y) ↔ (p^(j+1) ∣ a → p ∣ x) := by
  constructor
  · rintro ⟨y,h⟩ d
    have e := dvd_trans d h
    rw [dvd_sub_left (dvd_mul_right _ _),pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at e
    exact e
  · induction j generalizing a with
    | zero =>
      intro h
      by_cases d : p ∣ a
      · obtain ⟨y,hy⟩ := h (by simpa)
        exact ⟨y,by simp [hy]⟩
      obtain ⟨u,v,e⟩ := (hp.irreducible.isCoprime_or_dvd a).resolve_right d
      exact ⟨u*x,v*x,by linear_combination -x*e⟩
    | succ j ih =>
      intro h
      by_cases d : p ∣ a
      · obtain ⟨b,rfl⟩ := d
        obtain ⟨y,hy⟩ := ih b (fun hb => h (by rw [pow_succ' p (j+1)]; exact mul_dvd_mul_left _ hb))
        exact ⟨y,by simpa only [mul_sub,← mul_assoc,← pow_succ'] using mul_dvd_mul_left p hy⟩
      obtain ⟨u,v,e⟩ := (hp.irreducible.isCoprime_or_dvd a).resolve_right d
      exact ⟨u*x,p^(j+1)*v*x,by rw [pow_succ p (j+1)]; linear_combination -p^(j+1)*x*e⟩

private noncomputable def layer (M : Type*) [AddCommGroup M] [Module R M] (p : R) (j : ℕ) :=
  (LinearMap.range (LinearMap.lsmul R M (p^(j+1)))).mkQ.comp (LinearMap.lsmul R M (p^j))

private abbrev Active (a : Fin n → R) (p : R) (j : ℕ) := {i // p^(j+1) ∣ a i}

private theorem layerIso {a : Fin n → R} (ha : Presents M a) {p : R} (hp : Prime p) (j : ℕ) :
    Nonempty ((Active a p j → R ⧸ Ideal.span {p}) ≃ₗ[R] LinearMap.range (layer M p j)) := by
  classical
  obtain ⟨f,sur,ker⟩ := ha
  let I := Ideal.span {p}
  let g : (Fin n → R) →ₗ[R] (Active a p j → R ⧸ I) :=
    LinearMap.pi fun i => I.mkQ.comp (LinearMap.proj i.val)
  have gs : Function.Surjective g := by
    intro z
    choose y hy using fun i => Ideal.Quotient.mk_surjective (z i)
    refine ⟨fun i => if h : p^(j+1) ∣ a i then y ⟨i,h⟩ else 0,?_⟩
    funext i
    change Ideal.Quotient.mk I (if h : p^(j+1) ∣ a i.val then y ⟨i.val,h⟩ else 0) = _
    simp [i.property,hy]
  let L := layer M p j
  have eq : LinearMap.ker g = LinearMap.ker (L.comp f) := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,LinearMap.comp_apply]
    have left : g x = 0 ↔ ∀ i, p^(j+1) ∣ a i → p ∣ x i := by
      rw [funext_iff]
      simp [g,I,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,Active]
    rw [left]
    change _ ↔ Submodule.Quotient.mk (p^j • f x) = (0 : M ⧸ LinearMap.range
      (LinearMap.lsmul R M (p^(j+1))))
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h
      choose y hy using fun i => (scalarLayer hp j (a i) (x i)).mpr (h i)
      have e := (ker (p^j • x - p^(j+1) • y)).mpr hy
      rw [map_sub,map_smul,map_smul,sub_eq_zero] at e
      exact ⟨f y,e.symm⟩
    rintro ⟨z,hz⟩ i
    obtain ⟨y,rfl⟩ := sur z
    have e : f (p^j • x - p^(j+1) • y) = 0 := by
      rw [map_sub,map_smul,map_smul,sub_eq_zero]
      exact hz.symm
    exact (scalarLayer hp j (a i) (x i)).mp ⟨y i,(ker _ |>.mp e) i⟩
  have ran : LinearMap.range (L.comp f) = LinearMap.range L :=
    LinearMap.range_comp_of_range_eq_top L (LinearMap.range_eq_top.mpr sur)
  exact ⟨(g.quotKerEquivOfSurjective gs).symm.trans ((Submodule.quotEquivOfEq _ _ eq).trans
    ((L.comp f).quotKerEquivRange.trans (LinearEquiv.ofEq _ _ ran)))⟩

private theorem counts {m : ℕ} {a : Fin n → R} {b : Fin m → R}
    (ha : Presents M a) (hb : Presents M b) {p : R} (hp : Prime p) (j : ℕ) :
    Nat.card (Active a p j) = Nat.card (Active b p j) := by
  classical
  let I := Ideal.span {p}
  let : I.IsMaximal := ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero)
  let : Field (R ⧸ I) := Ideal.Quotient.field I
  obtain ⟨e⟩ := layerIso ha hp j
  obtain ⟨d⟩ := layerIso hb hp j
  have t := LinearEquiv.extendScalarsOfSurjective (S := R ⧸ I)
    Ideal.Quotient.mk_surjective (e.trans d.symm)
  have eq : finrank (R ⧸ I) (Active a p j → R ⧸ I) =
      finrank (R ⧸ I) (Active b p j → R ⧸ I) := t.finrank_eq
  simpa [Nat.card_eq_fintype_card,finrank_pi] using eq

private lemma lengthLe {m : ℕ} {a : Fin n → R} {b : Fin m → R}
    (ha : Standard M a) (hb : Standard M b) (ex : ∃ p : R, Prime p) : n ≤ m := by
  by_cases hn : n = 0
  · omega
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨p,hp,d⟩ : ∃ p, Prime p ∧ p ∣ a i := by
    by_cases h : a i = 0
    · obtain ⟨p,hp⟩ := ex
      exact ⟨p,hp,by rw [h]; exact dvd_zero _⟩
    obtain ⟨p,hp,d⟩ := WfDvdMonoid.exists_irreducible_factor (ha.2.1 i) h
    exact ⟨p,irreducible_iff_prime.mp hp,d⟩
  let f : Fin n → Active a p 0 := fun j =>
    ⟨j,by simpa using dvd_trans d (ha.1 i j (Nat.zero_le _))⟩
  have inj : Function.Injective f := fun _ _ e => congrArg Subtype.val e
  have le := Nat.card_le_card_of_injective f inj
  rw [counts ha.2.2 hb.2.2 hp] at le
  simpa using le.trans (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)

private lemma noPrime {a : Fin n → R} (ha : Standard M a) (no : ¬∃ p : R, Prime p) :
    (∀ i, a i = 0) ∧ finrank R M = n := by
  have z (i) : a i = 0 := by
    by_contra h
    obtain ⟨p,hp,_⟩ := WfDvdMonoid.exists_irreducible_factor (ha.2.1 i) h
    exact no ⟨p,irreducible_iff_prime.mp hp⟩
  obtain ⟨f,sur,ker⟩ := ha.2.2
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x h
    funext i
    simpa [z] using (ker x).mp h i
  exact ⟨z,by simpa using (LinearEquiv.ofBijective f ⟨inj,sur⟩).finrank_eq.symm⟩

private lemma suffix {a b : Fin n → R} (ha : Standard M a) (hb : Standard M b)
    {p : R} (hp : Prime p) (j : ℕ) (i : Fin n) (d : p^(j+1) ∣ a i) : p^(j+1) ∣ b i := by
  classical
  by_contra h
  have incl (k : Active b p j) : i < k.val :=
    lt_of_not_ge (fun e => h (dvd_trans k.property (hb.1 _ _ e)))
  let f : Active b p j → Active a p j := fun k =>
    ⟨k.val,dvd_trans d (ha.1 _ _ (incl k).le)⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : Active a p j => z.val) e)
  have card := counts hb.2.2 ha.2.2 hp j
  simp only [Nat.card_eq_fintype_card] at card
  obtain ⟨k,hk⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,card⟩).2 ⟨i,d⟩
  exact (incl k).ne (congrArg Subtype.val hk).symm

-- Beyond the largest finite exponent the active coordinates are exactly the free ones.
private lemma stable (b : Fin n → R) {p : R} (hp : Prime p) :
    ∃ bound : ℕ, ∀ j ≥ bound, ∀ i, p^(j+1) ∣ b i ↔ b i = 0 := by
  refine ⟨Finset.univ.sup (fun i => multiplicity p (b i)),fun j hj i => ?_⟩
  refine ⟨fun h => ?_,fun e => by rw [e]; exact dvd_zero _⟩
  by_contra ne
  have le : multiplicity p (b i) ≤ j :=
    le_trans (Finset.le_sup (f := fun i => multiplicity p (b i)) (Finset.mem_univ i)) hj
  exact (FiniteMultiplicity.of_prime_left hp ne).not_pow_dvd_of_multiplicity_lt
    (Nat.lt_succ_of_le le) h

private lemma entryDvd {a b : Fin n → R} (ha : Standard M a) (hb : Standard M b)
    (ex : ∃ p : R, Prime p) (i : Fin n) : a i ∣ b i := by
  by_cases z : a i = 0
  · obtain ⟨p,hp⟩ := ex
    obtain ⟨j,hj⟩ := stable b hp
    have e := (hj j le_rfl i).mp (suffix ha hb hp j i (by rw [z]; exact dvd_zero _))
    rw [e]
    exact dvd_zero _
  rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le z]
  intro p hp
  apply le_of_eq
  apply ENat.eq_of_forall_natCast_le_iff
  intro k
  rw [← pow_dvd_iff_le_emultiplicity,← pow_dvd_iff_le_emultiplicity]
  cases k with
  | zero => simp
  | succ k => exact ⟨suffix ha hb hp k i,suffix hb ha hp k i⟩

/-- mod.pid.structure.proof-by-smith step 2 and mod.pid.structure.proof-by-large-orders step 5.
The ordered ideals include the zero ideals for the free rank. -/
theorem uniqueness {m : ℕ} {a : Fin n → R} {b : Fin m → R}
    (ha : Standard M a) (hb : Standard M b) :
    ∃ h : n = m, ∀ i, Ideal.span {a i} = Ideal.span {b (Fin.cast h i)} := by
  by_cases ex : ∃ p : R, Prime p
  · have eq := le_antisymm (lengthLe ha hb ex) (lengthLe hb ha ex)
    subst m
    exact ⟨rfl,fun i => Ideal.span_singleton_eq_span_singleton.mpr
      (associated_of_dvd_dvd (entryDvd ha hb ex i) (entryDvd hb ha ex i))⟩
  exact ⟨(noPrime ha ex).2.symm.trans (noPrime hb ex).2,fun i =>
    by rw [(noPrime ha ex).1,(noPrime hb ex).1]⟩

-- Step 2. Split the least common multiple into coprime divisors.
private lemma partitionLCM {a b c : R} (ha : a ≠ 0) (lcm : ∀ t, a ∣ t ↔ b ∣ t ∧ c ∣ t) :
    ∃ u v, u ∣ b ∧ v ∣ c ∧ IsCoprime u v ∧ u*v = a := by
  have split (p : R) (hp : Prime p) (j : ℕ) (d : p^j ∣ a) : p^j ∣ b ∨ p^j ∣ c := by
    by_cases h : j = 0
    · simp [h]
    have pa := dvd_trans (dvd_pow_self p h) d
    obtain ⟨w,hw⟩ := pa
    have rule (z : R) (hz : z ∣ a) (bad : ¬p^j ∣ z) : z ∣ w := by
      obtain ⟨t,ht⟩ := hz
      have pt : p ∣ t := by
        by_contra e
        exact bad ((hp.coprime_iff_not_dvd.mpr e).pow_left.dvd_of_dvd_mul_right (ht ▸ d))
      obtain ⟨q,rfl⟩ := pt
      exact ⟨q,mul_left_cancel₀ hp.ne_zero (by rw [← hw,ht]; ring)⟩
    by_contra! e
    obtain ⟨hb,hc⟩ := (lcm a).mp dvd_rfl
    have aw := (lcm w).mpr ⟨rule b hb e.1,rule c hc e.2⟩
    have one : p ∣ 1 := (mul_dvd_mul_iff_right (right_ne_zero_of_mul (hw ▸ ha : p*w ≠ 0))).mp
      (by rw [one_mul,← hw]; exact aw)
    exact hp.not_isUnit (isUnit_of_dvd_one one)
  suffices ∀ d : R, d ∣ a → ∃ u v, u ∣ b ∧ v ∣ c ∧ IsCoprime u v ∧ u*v = d from this a dvd_rfl
  intro d
  induction d using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => simp [ha]
  | h1 h => exact fun _ => ⟨_,1,h.dvd,one_dvd _,isCoprime_one_right,mul_one _⟩
  | hpr j hp =>
    intro h
    rcases split _ hp j h with e|e
    · exact ⟨_,1,e,one_dvd _,isCoprime_one_right,mul_one _⟩
    exact ⟨1,_,one_dvd _,e,isCoprime_one_left,one_mul _⟩
  | @hcp x y h ih jh =>
    intro d
    obtain ⟨u,v,ub,vc,uv,rfl⟩ := ih (dvd_trans (dvd_mul_right _ _) d)
    obtain ⟨s,t,sb,tc,st,rfl⟩ := jh (dvd_trans (dvd_mul_left _ _) d)
    have cop := isRelPrime_iff_isCoprime.mp h
    rw [IsCoprime.mul_left_iff,IsCoprime.mul_right_iff,IsCoprime.mul_right_iff] at cop
    exact ⟨u*s,v*t,cop.1.1.mul_dvd ub sb,cop.2.2.mul_dvd vc tc,
      (uv.mul_right cop.1.2).mul_left (cop.2.1.symm.mul_right st),by ring⟩

private def OrderOf (x : M) (b : R) := ∀ t : R, t • x = 0 ↔ b ∣ t

omit [IsDomain R] in
private lemma order (x : M) : OrderOf x (generator (Ideal.torsionOf R M x)) :=
  fun _ => (Ideal.mem_torsionOf_iff _ _).symm.trans (mem_iff_generator_dvd _)

private lemma combine {x y : M} {b c : R} (hb : b ≠ 0) (hc : c ≠ 0)
    (hx : OrderOf x b) (hy : OrderOf y c) :
    ∃ z : M, ∀ t : R, t • z = 0 ↔ t • x = 0 ∧ t • y = 0 := by
  let I := Ideal.torsionOf R M x ⊓ Ideal.torsionOf R M y
  let a := generator I
  have lcm (t) : a ∣ t ↔ b ∣ t ∧ c ∣ t := by
    rw [← hx,← hy]
    exact (mem_iff_generator_dvd I).symm
  have ha := ne_zero_of_dvd_ne_zero (mul_ne_zero hb hc)
    ((lcm _).mpr ⟨dvd_mul_right _ _,dvd_mul_left _ _⟩)
  obtain ⟨u,v,⟨s,hs⟩,⟨r,hr⟩,cop,eq⟩ := partitionLCM ha lcm
  have left (t : R) : t • s • x = 0 ↔ u ∣ t := by
    rw [← mul_smul,hx,hs,mul_dvd_mul_iff_right (right_ne_zero_of_mul (hs ▸ hb : u*s ≠ 0))]
  have right (t : R) : t • r • y = 0 ↔ v ∣ t := by
    rw [← mul_smul,hy,hr,mul_dvd_mul_iff_right (right_ne_zero_of_mul (hr ▸ hc : v*r ≠ 0))]
  refine ⟨s • x + r • y,fun t => ?_⟩
  rw [smul_add,hx,hy,← lcm,← eq]
  constructor
  · intro e
    apply cop.mul_dvd
    · apply cop.dvd_of_dvd_mul_right (y := t)
      rw [← left,mul_comm,mul_smul,eq_neg_of_add_eq_zero_left e,smul_neg,← mul_smul,
        (right _).mpr (dvd_mul_right _ _),neg_zero]
    · apply cop.symm.dvd_of_dvd_mul_right (y := t)
      rw [← right,mul_comm,mul_smul,eq_neg_of_add_eq_zero_right e,smul_neg,← mul_smul,
        (left _).mpr (dvd_mul_right _ _),neg_zero]
  intro d
  rw [(left _).mpr (dvd_trans (dvd_mul_right _ _) d),
    (right _).mpr (dvd_trans (dvd_mul_left _ _) d),add_zero]

private lemma largest [Module.Finite R M] (tor : Module.IsTorsion R M) :
    ∃ (x : M) (a : R), a ≠ 0 ∧ OrderOf x a ∧ ∀ z : M, a • z = 0 := by
  classical
  have ne (x : M) : generator (Ideal.torsionOf R M x) ≠ 0 := by
    obtain ⟨r,h⟩ := @tor x
    exact ne_zero_of_dvd_ne_zero (nonZeroDivisors.ne_zero r.property) ((order x _).mp h)
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  have fold (s : Finset (Fin n)) : ∃ x : M, ∀ t : R, t • x = 0 → ∀ i ∈ s, t • v i = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | insert i s _ ih =>
      obtain ⟨y,hy⟩ := ih
      obtain ⟨z,hz⟩ := combine (ne (v i)) (ne y) (order _) (order _)
      refine ⟨z,fun t ht j hj => ?_⟩
      obtain ⟨hi,hs⟩ := (hz t).mp ht
      rcases Finset.mem_insert.mp hj with rfl|e
      · exact hi
      exact hy t hs j e
  obtain ⟨x,hx⟩ := fold Finset.univ
  let a := generator (Ideal.torsionOf R M x)
  refine ⟨x,a,ne x,order x,?_⟩
  have le : span R (range v) ≤ LinearMap.ker (LinearMap.lsmul R M a) := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx a ((order x a).mpr dvd_rfl) i (Finset.mem_univ _)
  rw [hv] at le
  exact fun z => le (mem_top : z ∈ (⊤ : Submodule R M))

-- Step 3. Extend across a single generator.
private lemma extendOne {a : R} (ha : a ≠ 0) (kill : ∀ z : M, a • z = 0)
    (N : Submodule R M) (g : N →ₗ[R] R ⧸ Ideal.span {a}) (y : M) :
    ∃ (D : Submodule R M) (h : N ≤ D) (G : D →ₗ[R] R ⧸ Ideal.span {a}),
      y ∈ D ∧ ∀ n : N, G (Submodule.inclusion h n) = g n := by
  let I := Ideal.span {a}
  let l := LinearMap.toSpanSingleton R M y
  let J := N.comap l
  let c := generator J
  have cy : c • y ∈ N := generator_mem J
  obtain ⟨e,he⟩ := (mem_iff_generator_dvd J).mp (show a ∈ J from
    show a • y ∈ N by rw [kill]; exact N.zero_mem)
  change a = c*e at he
  have en := right_ne_zero_of_mul (he ▸ ha : c*e ≠ 0)
  let z : N := ⟨_,cy⟩
  have ez : e • z = 0 := Subtype.ext (show e • c • y = 0 by rw [← mul_smul,mul_comm,← he,kill])
  obtain ⟨w,hw⟩ : ∃ w : R ⧸ I, g z = c • w := by
    obtain ⟨b,hb⟩ := I.mkQ_surjective (g z)
    have h : I.mkQ (e*b) = 0 := by
      rw [← smul_eq_mul,map_smul,hb,← map_smul,ez,map_zero]
    have div : a ∣ e*b := Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero I).mp h)
    rw [he,mul_comm c,mul_dvd_mul_iff_left en] at div
    obtain ⟨t,rfl⟩ := div
    exact ⟨I.mkQ t,by rw [← hb,← map_smul]; rfl⟩
  let F := N.subtype.coprod l
  let H := g.coprod (LinearMap.toSpanSingleton R (R ⧸ I) w)
  have well : LinearMap.ker F.rangeRestrict ≤ LinearMap.ker H := by
    rintro ⟨n,r⟩ hn
    have eq : n.val + r • y = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hn)
    have ry : r • y ∈ N := by rw [eq_neg_of_add_eq_zero_right eq]; exact N.neg_mem n.property
    obtain ⟨s,hs⟩ := (mem_iff_generator_dvd J).mp (show r ∈ J from ry)
    change r = c*s at hs
    have ns : n = -(s • z) := Subtype.ext (show n.val = -(s • c • y) by
      rw [← mul_smul,mul_comm,← hs]; exact eq_neg_of_add_eq_zero_left eq)
    change g n + r • w = 0
    rw [ns,map_neg,map_smul,hw,← mul_smul,mul_comm,← hs,neg_add_cancel]
  have sub : N ≤ LinearMap.range F := fun x hx => ⟨(⟨x,hx⟩,0),by simp [F]⟩
  let G := LinearMap.liftOfSurjective F.surjective_rangeRestrict ⟨H,well⟩
  refine ⟨_,sub,G,⟨(0,1),by simp [F,l]⟩,fun n => ?_⟩
  rw [show Submodule.inclusion sub n = F.rangeRestrict (n,0) from Subtype.ext (by simp [F])]
  simp [G,H]

private lemma retract [Module.Finite R M] {x : M} {a : R} (ha : a ≠ 0)
    (ord : OrderOf x a) (kill : ∀ z : M, a • z = 0) :
    ∃ g : M →ₗ[R] R ⧸ Ideal.span {a}, g x = 1 := by
  let I := Ideal.span {a}
  let l := LinearMap.toSpanSingleton R M x
  have well : LinearMap.ker l.rangeRestrict ≤ LinearMap.ker I.mkQ := by
    intro t ht
    exact (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.mem_span_singleton.mpr
      ((ord t).mp (congrArg Subtype.val (LinearMap.mem_ker.mp ht))))
  let g := LinearMap.liftOfSurjective l.surjective_rangeRestrict ⟨I.mkQ,well⟩
  have aux (N : Submodule R M) : ∀ (h : x ∈ N) (f : N →ₗ[R] R ⧸ I), f ⟨x,h⟩ = 1 →
      ∃ G : M →ₗ[R] R ⧸ I, G x = 1 := by
    induction N using IsNoetherian.induction with
    | _ N ih =>
      intro h f hf
      by_cases top : N = ⊤
      · subst N
        exact ⟨f.comp (LinearEquiv.ofTop _ rfl).symm.toLinearMap,hf⟩
      obtain ⟨y,hy⟩ := exists_mem_notMem_of_lt (lt_top_iff_ne_top.mpr top)
      obtain ⟨D,sub,F,mem,ext⟩ := extendOne ha kill N f y
      exact ih D (lt_of_le_not_ge sub (fun le => hy.2 (le mem))) (sub h) F
        ((ext ⟨x,h⟩).trans hf)
  have h : x ∈ LinearMap.range l := ⟨1,by simp [l]⟩
  apply aux _ h g
  rw [show (⟨x,h⟩ : LinearMap.range l) = l.rangeRestrict 1 from Subtype.ext (by simp [l])]
  simp [g]

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma killed {d : Fin n → R} (h : Presents M d) {a : R} (kill : ∀ z : M, a • z = 0)
    (i) : d i ∣ a := by
  obtain ⟨f,_,ker⟩ := h
  have e : f (a • (1 : Fin n → R)) = 0 := by rw [map_smul,kill]
  simpa using (ker _ |>.mp e) i

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma appendBlock {k : ℕ} (N : Submodule R M) {d : Fin n → R} (h : Standard N d)
    (a : R) (nu : ¬ IsUnit a) (kill : ∀ z : N, a • z = 0)
    (G : (Fin k → R) →ₗ[R] M) (rel : ∀ t, G t ∈ N ↔ ∀ i, a ∣ t i)
    (zero : ∀ t, G t ∈ N → G t = 0) (cover : ∀ x, ∃ t, x - G t ∈ N) :
    ∃ (l : ℕ) (b : Fin l → R), Standard M b := by
  have dvd := killed h.2.2 kill
  obtain ⟨chain,units,f,sur,ker⟩ := h
  let b := Fin.append d (fun _ : Fin k => a)
  let l := LinearMap.funLeft R R (Fin.castAdd k : Fin n → Fin (n+k))
  let r := LinearMap.funLeft R R (Fin.natAdd n : Fin k → Fin (n+k))
  let F := N.subtype.comp (f.comp l) + G.comp r
  refine ⟨n+k,b,?_,?_,F,?_,?_⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [b,dvd]
    all_goals first | exact chain _ _ | (simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd]; omega)
  · intro i
    cases i using Fin.addCases <;> simp [b,nu,units]
  · intro x
    obtain ⟨t,ht⟩ := cover x
    obtain ⟨s,hs⟩ := sur ⟨_,ht⟩
    refine ⟨Fin.append s t,?_⟩
    have le : l (Fin.append s t) = s := by ext; simp [l]
    have re : r (Fin.append s t) = t := by ext; simp [r]
    change (f (l _)).val + G (r _) = _
    rw [le,re,hs]
    exact sub_add_cancel _ _
  · intro x
    change (f (l x)).val + G (r x) = 0 ↔ _
    constructor
    · intro e
      have mem : G (r x) ∈ N := by
        rw [eq_neg_of_add_eq_zero_right e]
        exact N.neg_mem (f _).property
      rw [zero _ mem,add_zero] at e
      intro i
      cases i using Fin.addCases with
      | left i => simpa [b] using (show d i ∣ x (Fin.castAdd k i) from (ker _ |>.mp (Subtype.ext e)) i)
      | right i => simpa [b] using (show a ∣ x (Fin.natAdd n i) from (rel _ |>.mp mem) i)
    intro e
    have fl : f (l x) = 0 := (ker _).mpr fun i => by simpa [b,l] using e (Fin.castAdd k i)
    have gr : G (r x) ∈ N := (rel _).mpr fun i => by simpa [b,r] using e (Fin.natAdd n i)
    simp [fl,zero _ gr]

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma complement {a : R} {x : M} (ord : OrderOf x a)
    (g : M →ₗ[R] R ⧸ Ideal.span {a}) (gx : g x = 1) :
    ∃ p : M →ₗ[R] LinearMap.ker g, Function.Surjective p ∧ p x = 0 := by
  let I := Ideal.span {a}
  let l := LinearMap.toSpanSingleton R M x
  have well : LinearMap.ker I.mkQ ≤ LinearMap.ker l := fun t ht =>
    (ord t).mpr (Ideal.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero I).mp ht))
  let s := LinearMap.liftOfSurjective I.mkQ_surjective ⟨l,well⟩
  have eval (t) : s (I.mkQ t) = l t := LinearMap.equivOfSurjective_apply _ well
  have sec (z) : g (s z) = z := by
    obtain ⟨t,rfl⟩ := I.mkQ_surjective z
    rw [eval]
    simp [l,gx,Algebra.smul_def,I]
  let p := (LinearMap.id - s.comp g).codRestrict (LinearMap.ker g)
    (fun z => by simp [sec])
  refine ⟨p,fun z => ⟨z.val,Subtype.ext ?_⟩,Subtype.ext ?_⟩
  · change z.val - s (g z.val) = z.val
    rw [LinearMap.mem_ker.mp z.property,map_zero,sub_zero]
  · change x - s (g x) = 0
    rw [gx,show (1 : R ⧸ I) = I.mkQ 1 by simp]
    rw [eval]
    simp [l]

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma cyclicStep {a : R} {x : M} (ord : OrderOf x a)
    (kill : ∀ z : M, a • z = 0) (nu : ¬IsUnit a)
    (g : M →ₗ[R] R ⧸ Ideal.span {a}) (gx : g x = 1)
    {d : Fin n → R} (h : Standard (LinearMap.ker g) d) :
    ∃ (l : ℕ) (b : Fin l → R), Standard M b := by
  let G : (Fin 1 → R) →ₗ[R] M := (LinearMap.toSpanSingleton R M x).comp (LinearMap.proj 0)
  have e (t) : g (G t) = Ideal.Quotient.mk (Ideal.span {a}) (t 0) := by
    simp [G,gx,Algebra.smul_def]
  have rel (t) : G t ∈ LinearMap.ker g ↔ ∀ i, a ∣ t i := by
    rw [LinearMap.mem_ker,e,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
    exact ⟨fun ht i => Subsingleton.elim (0 : Fin 1) i ▸ ht,fun ht => ht 0⟩
  apply appendBlock _ h a nu (fun z => Subtype.ext (kill z.val)) G rel
  · exact fun t ht => (ord _).mpr ((rel t).mp ht 0)
  intro z
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (g z)
  exact ⟨fun _ => t,by rw [LinearMap.mem_ker,map_sub,e,ht,sub_self]⟩

-- Step 4. Track the accumulated summands as kernels of projections from T.
universe v
private theorem torsionPart {T : Type v} [AddCommGroup T] [Module R T] [Module.Finite R T]
    (tor : Module.IsTorsion R T) : ∃ (n : ℕ) (d : Fin n → R), Standard T d := by
  have loop (K : Submodule R T) : ∀ (X : Type v) [AddCommGroup X] [Module R X]
      (q : T →ₗ[R] X), Function.Surjective q → LinearMap.ker q = K →
      ∃ (n : ℕ) (d : Fin n → R), Standard X d := by
    induction K using IsNoetherian.induction with
    | _ K ih =>
      intro X _ _ q sur eq
      let : Module.Finite R X := Module.Finite.of_surjective q sur
      have tx : Module.IsTorsion R X := by
        intro z
        obtain ⟨u,rfl⟩ := sur z
        obtain ⟨r,hr⟩ := @tor u
        exact ⟨r,by change r.val • q u = 0; rw [← map_smul,show r.val • u = 0 from hr,map_zero]⟩
      rcases subsingleton_or_nontrivial X with tr|nt
      · exact ⟨0,Fin.elim0,by intro i; exact Fin.elim0 i,by simp,0,
          fun z => ⟨0,Subsingleton.elim _ _⟩,by simp⟩
      obtain ⟨x,a,ha,ord,kill⟩ := largest tx
      have nu : ¬IsUnit a := by
        intro unit
        obtain ⟨z,hz⟩ := exists_ne (0 : X)
        obtain ⟨r,hr⟩ := (unit.dvd : a ∣ 1)
        exact hz (by rw [← one_smul R z,hr,mul_comm,mul_smul,kill,smul_zero])
      have nx : x ≠ 0 := fun h => nu (isUnit_of_dvd_one ((ord 1).mp (by simp [h])))
      obtain ⟨g,gx⟩ := retract ha ord kill
      obtain ⟨p,sp,px⟩ := complement ord g gx
      have lt : K < LinearMap.ker (p.comp q) := by
        rw [← eq]
        apply lt_of_le_not_ge
        · intro z hz
          rw [LinearMap.mem_ker,LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero]
        obtain ⟨y,hy⟩ := sur x
        intro le
        exact nx (hy ▸ LinearMap.mem_ker.mp (le (show y ∈ LinearMap.ker (p.comp q) by
          rw [LinearMap.mem_ker,LinearMap.comp_apply,hy,px])))
      obtain ⟨_,_,h⟩ := ih _ lt _ (p.comp q) (sp.comp sur) rfl
      exact cyclicStep ord kill nu g gx h
  exact loop _ T LinearMap.id Function.surjective_id rfl

/-- mod.pid.structure.proof-by-large-orders. Split off a lifted basis of the torsion-free
quotient and use the successive maximal-order cyclic summands of the torsion module. -/
theorem byLargeOrders [Module.Finite R M] : ∃ (n : ℕ) (d : Fin n → R), Standard M d := by
  let T := Submodule.torsion R M
  let b := Module.finBasis R (M ⧸ T)
  obtain ⟨s,hs⟩ := T.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr T.mkQ_surjective)
  let G := s.comp b.equivFun.symm.toLinearMap
  have lift (t) : T.mkQ (G t) = b.equivFun.symm t := LinearMap.congr_fun hs _
  have rel (t) : G t ∈ T ↔ t = 0 := by
    rw [← Submodule.Quotient.mk_eq_zero,← T.mkQ_apply,lift]
    exact (map_eq_zero_iff _ b.equivFun.symm.injective)
  obtain ⟨n,d,h⟩ := torsionPart (T := T) (R := R) Submodule.torsion_isTorsion
  apply appendBlock T h 0 (by simp) (by simp) G
  · intro t
    rw [rel,funext_iff]
    simp
  · intro t ht
    rw [(rel t).mp ht,map_zero]
  intro z
  exact ⟨b.equivFun (T.mkQ z),by rw [← Submodule.Quotient.mk_eq_zero,← T.mkQ_apply,
    map_sub,lift,LinearEquiv.symm_apply_apply,sub_self]⟩

-- Relate the padded presentation to the literal product in the statement.
variable {k r : ℕ}

private def pad (a : Fin k → R) (r : ℕ) := Fin.append a (0 : Fin r → R)

def Decomposition (M : Type*) [AddCommGroup M] [Module R M] (r : ℕ) (a : Fin k → R) :=
  Chain a ∧ (∀ i, a i ≠ 0 ∧ ¬ IsUnit (a i)) ∧
  Nonempty (M ≃ₗ[R] ((Fin r → R) × (∀ i, R ⧸ Ideal.span {a i})))

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma productIff (a : Fin k → R) (r : ℕ) :
    Presents M (pad a r) ↔ Nonempty (M ≃ₗ[R] ((Fin r → R) × (∀ i, R ⧸ Ideal.span {a i}))) := by
  let f : (Fin (k+r) → R) →ₗ[R] ((Fin r → R) × (∀ i, R ⧸ Ideal.span {a i})) :=
    (LinearMap.funLeft R R (Fin.natAdd k)).prod (LinearMap.pi fun i =>
      (Ideal.span {a i}).mkQ.comp (LinearMap.proj (Fin.castAdd r i)))
  have sur : Function.Surjective f := by
    rintro ⟨x,y⟩
    choose z hz using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨Fin.append z x,Prod.ext ?_ ?_⟩
    · funext i
      simp [f]
    funext i
    simp [f,hz]
  have ker (x) : f x = 0 ↔ ∀ i, pad a r i ∣ x i := by
    rw [Prod.ext_iff,funext_iff,funext_iff]
    simp only [f,LinearMap.prod_apply]
    constructor
    · rintro ⟨l,h⟩ i
      cases i using Fin.addCases with
      | left i => simpa [pad,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] using h i
      | right i => simpa [pad] using l i
    intro h
    exact ⟨fun i => by simpa [pad] using h (Fin.natAdd k i),
      fun i => by simpa [pad,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton] using h (Fin.castAdd r i)⟩
  constructor
  · rintro ⟨g,gs,gk⟩
    have eq : LinearMap.ker g = LinearMap.ker f := by ext x; simp [gk,ker]
    exact ⟨(g.quotKerEquivOfSurjective gs).symm.trans
      ((Submodule.quotEquivOfEq _ _ eq).trans (f.quotKerEquivOfSurjective sur))⟩
  rintro ⟨e⟩
  exact ⟨e.symm.toLinearMap.comp f,e.symm.surjective.comp sur,fun x => by simp [ker]⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma unpad {d : Fin n → R} (h : Standard M d) :
    ∃ (r k : ℕ) (a : Fin k → R), Decomposition M r a := by
  classical
  obtain ⟨k,r,eq,cut⟩ : ∃ (k r : ℕ), n = k+r ∧ ∀ i, d i = 0 ↔ k ≤ i.val := by
    by_cases ex : ∃ i, d i = 0
    · let s := Finset.univ.filter fun i => d i = 0
      have ne : s.Nonempty := by simpa [s,Finset.Nonempty] using ex
      let i := s.min' ne
      have z := (Finset.mem_filter.mp (s.min'_mem ne)).2
      refine ⟨i.val,n-i.val,by omega,fun j => ⟨fun hj =>
        s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),fun le => ?_⟩⟩
      have dvd := h.1 i j le
      rwa [show d i = 0 from z,zero_dvd_iff] at dvd
    exact ⟨n,0,rfl,fun i => iff_of_false (fun z => ex ⟨i,z⟩) (not_le.mpr i.isLt)⟩
  subst n
  let a (i : Fin k) := d (Fin.castAdd r i)
  have eq : pad a r = d := by
    funext i
    cases i using Fin.addCases with
    | left i => simp [pad,a]
    | right i => simp [pad,(cut (Fin.natAdd k i)).mpr (by simp)]
  refine ⟨r,k,a,fun i j le => h.1 _ _ (show (Fin.castAdd r i) ≤ Fin.castAdd r j from le),fun i =>
    ⟨fun z => (not_le.mpr i.isLt) ((cut _).mp z),h.2.1 _⟩, (productIff _ _).mp ?_⟩
  rw [eq]
  exact h.2.2

omit [IsPrincipalIdealRing R] in
private lemma padded {a : Fin k → R} (h : Decomposition M r a) : Standard M (pad a r) := by
  refine ⟨?_,?_,(productIff _ _).mpr h.2.2⟩
  · intro i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;> simp [pad]
    all_goals first | exact h.1 _ _ | (simp only [Fin.le_def,Fin.val_castAdd,Fin.val_natAdd]; omega)
  intro i
  cases i using Fin.addCases <;> simp [pad,fun j => (h.2.1 j).2]

private lemma width {l s : ℕ} {a : Fin k → R} {b : Fin l → R}
    (ha : Decomposition M r a) (hb : Decomposition M s b) : k ≤ l := by
  obtain ⟨eq,e⟩ := uniqueness (padded ha) (padded hb)
  by_contra! lt
  let i : Fin k := ⟨l,lt⟩
  let j : Fin s := ⟨0,by omega⟩
  have id : Fin.cast eq (Fin.castAdd r i) = Fin.natAdd l j := by ext; simp [i,j]
  have t := e (Fin.castAdd r i)
  rw [id] at t
  exact (ha.2.1 i).1 (Ideal.span_singleton_eq_bot.mp (by simpa [pad] using t))

/-- mod.pid.structure.proof-by-smith and mod.pid.structure.proof-by-large-orders, uniqueness. -/
theorem uniqueFactors {l s : ℕ} {a : Fin k → R} {b : Fin l → R}
    (ha : Decomposition M r a) (hb : Decomposition M s b) :
    r = s ∧ ∃ h : k = l, ∀ i, Ideal.span {a i} = Ideal.span {b (Fin.cast h i)} := by
  obtain ⟨eq,e⟩ := uniqueness (padded ha) (padded hb)
  have kl := le_antisymm (width ha hb) (width hb ha)
  subst l
  have rs : r = s := by omega
  subst s
  exact ⟨rfl,rfl,fun i => by simpa [pad] using e (Fin.castAdd r i)⟩

/-- mod.pid.structure.proof-by-smith, existence in product form. -/
theorem smithProduct [Module.Finite R M] : ∃ (r k : ℕ) (a : Fin k → R), Decomposition M r a := by
  obtain ⟨_,_,h⟩ := bySmith (R := R) (M := M)
  exact unpad h

/-- mod.pid.structure.proof-by-large-orders, existence in product form. -/
theorem ordersProduct [Module.Finite R M] : ∃ (r k : ℕ) (a : Fin k → R), Decomposition M r a := by
  obtain ⟨_,_,h⟩ := byLargeOrders (R := R) (M := M)
  exact unpad h

def Classification (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  (∃ (r k : ℕ) (a : Fin k → R), Decomposition M r a) ∧
  ∀ {r s k l : ℕ} {a : Fin k → R} {b : Fin l → R},
    Decomposition M r a → Decomposition M s b →
      r = s ∧ ∃ h : k = l, ∀ i, Ideal.span {a i} = Ideal.span {b (Fin.cast h i)}

/-- mod.pid.structure.proof-by-smith. Both parts, via a presentation and the prime layers. -/
theorem classificationSmith [Module.Finite R M] : Classification R M :=
  ⟨smithProduct,fun ha hb => uniqueFactors ha hb⟩

/-- mod.pid.structure.proof-by-large-orders. Both parts, via cyclic splittings and the same layers. -/
theorem classificationOrders [Module.Finite R M] : Classification R M :=
  ⟨ordersProduct,fun ha hb => uniqueFactors ha hb⟩
end Arche.Lessons.ModulesPid.Structure
