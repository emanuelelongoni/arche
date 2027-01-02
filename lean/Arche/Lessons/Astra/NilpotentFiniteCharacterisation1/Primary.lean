import Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Series
import Mathlib
import Arche.Lessons.Nilpotent.DirectProductOfSylows

namespace Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Primary
open Subgroup Arche.Lessons.Nilpotent.DirectProductOfSylows
variable {G : Type*} [Group G] {k : ℕ}

lemma sparse (x : Fin k → G) (i : Fin k) (h : ∀ j, j ≠ i → x j = 1) :
    (List.ofFn x).prod = x i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      have e : (fun j : Fin k => x j.succ) = fun _ => 1 :=
        funext fun j => h _ j.succ_ne_zero
      simp [e]
    | succ i =>
      rw [h _ (Fin.succ_ne_zero i).symm, one_mul]
      exact ih _ i fun j hj => h _ fun he => hj (Fin.succ_injective _ he)

variable {P : Fin k → Subgroup G} (μ : (∀ i, P i) ≃* G)
  (hm : ∀ x, μ x = (List.ofFn fun i => (x i : G)).prod)
  (cop : Pairwise fun i j => (Nat.card (P i)).Coprime (Nat.card (P j)))

include hm in
lemma single (i : Fin k) (a : P i) : μ (Pi.mulSingle i a) = a := by
  rw [hm, sparse _ i]
  · simp
  · intro j hj
    simp [Pi.mulSingle_eq_of_ne hj]

include cop in
lemma orders [Finite G] (x : ∀ i, P i) :
    Pairwise fun i j => (orderOf (x i)).Coprime (orderOf (x j)) :=
  fun i j h => Nat.Coprime.of_dvd_left (orderOf_dvd_natCard (x i))
    (Nat.Coprime.of_dvd_right (orderOf_dvd_natCard (x j)) (cop h))

include cop hm in
lemma elements [Finite G] (x : ∀ i, P i) :
    orderOf (μ x) = ∏ i, orderOf (x i) ∧ ∀ i, ∃ n : ℕ, μ x ^ n = (x i : G) := by
  have co := orders cop x
  refine ⟨by rw [μ.orderOf_eq,Pi.orderOf]; exact Finset.lcm_eq_prod (co.set_pairwise _), ?_⟩
  intro i
  have c : (orderOf (x i)).Coprime (∏ j ∈ Finset.univ.erase i, orderOf (x j)) :=
    Nat.Coprime.prod_right fun j hj => co (Finset.mem_erase.mp hj).1.symm
  obtain ⟨u,hi,hj⟩ := Nat.chineseRemainder c 1 0
  refine ⟨u,?_⟩
  rw [← map_pow, ← single μ hm i (x i)]
  apply congrArg μ
  funext j
  rw [Pi.pow_apply]
  by_cases h : j = i
  · subst j
    rw [Pi.mulSingle_eq_same, ← pow_mod_orderOf, show u % orderOf (x i) = 1 % _ from hi,
      pow_mod_orderOf, pow_one]
  · rw [Pi.mulSingle_eq_of_ne h]
    exact orderOf_dvd_iff_pow_eq_one.mp ((Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)).trans (Nat.modEq_zero_iff_dvd.mp hj))

include hm cop in
lemma member [Finite G] (H : Subgroup G) (x : ∀ i, P i) :
    μ x ∈ H ↔ ∀ i, (x i : G) ∈ H := by
  constructor
  · intro hx i
    obtain ⟨n,hn⟩ := (elements μ hm cop x).2 i
    rw [← hn]
    exact H.pow_mem hx _
  · intro hx
    rw [hm]
    apply H.list_prod_mem
    intro g hg
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hg
    exact hx i

variable [Finite G]

def assemble (B : ∀ i, Subgroup (P i)) : Subgroup G :=
  (Subgroup.pi Set.univ B).map μ.toMonoidHom

omit [Finite G] in
lemma assembled (B : ∀ i, Subgroup (P i)) (x : ∀ i, P i) :
    μ x ∈ assemble μ B ↔ ∀ i, x i ∈ B i := by
  simp [assemble, mem_pi]

include hm cop in
def correspondence : Subgroup G ≃o (∀ i, Subgroup (P i)) where
  toFun H i := H.subgroupOf (P i)
  invFun := assemble μ
  left_inv H := by
    ext y
    obtain ⟨x,rfl⟩ := μ.surjective y
    exact (assembled μ _ x).trans (member μ hm cop H x).symm
  right_inv B := by
    funext i
    ext a
    change (a:G) ∈ assemble μ B ↔ _
    rw [← single μ hm i a,assembled]
    constructor
    · intro h
      simpa using h i
    · intro h j
      by_cases he : j = i
      · subst j; simpa using h
      · rw [Pi.mulSingle_eq_of_ne he]; exact one_mem _
  map_rel_iff' := by
    intro H K
    constructor
    · intro h y hy
      obtain ⟨x,rfl⟩ := μ.surjective y
      exact (member μ hm cop K x).mpr fun i => h i ((member μ hm cop H x).mp hy i)
    · exact fun h i _ ha => h ha

include hm cop in
lemma normals (H : Subgroup G) : H.Normal ↔ ∀ i, (H.subgroupOf (P i)).Normal := by
  constructor
  · intro _ i; infer_instance
  · intro h
    constructor
    intro a ha g
    obtain ⟨x,rfl⟩ := μ.surjective a
    obtain ⟨y,rfl⟩ := μ.surjective g
    rw [← map_inv,← map_mul,← map_mul]
    exact (member μ hm cop H _).mpr fun i =>
      (h i).conj_mem (x i) ((member μ hm cop H _).mp ha i) (y i)

include hm cop in
lemma quotients (N : Subgroup G) [N.Normal] :
    Nonempty ((G ⧸ N) ≃* (∀ i, (P i) ⧸ (N.subgroupOf (P i)))) := by
  let q := fun i => QuotientGroup.mk' (N.subgroupOf (P i))
  let f : G →* (∀ i, (P i) ⧸ (N.subgroupOf (P i))) :=
    MonoidHom.mk' (fun g i => q i (μ.symm g i)) (by intro a b; ext; simp)
  have eq (x : ∀ i, P i) (i) : f (μ x) i = q i (x i) := by
    change q i (μ.symm (μ x) i) = _
    rw [μ.symm_apply_apply]
  have onto : Function.Surjective f := by
    intro v
    choose x hx using fun i => QuotientGroup.mk'_surjective (N.subgroupOf (P i)) (v i)
    exact ⟨μ x, funext fun i => (eq x i).trans (hx i)⟩
  have ker : N = f.ker := by
    ext g
    obtain ⟨x,rfl⟩ := μ.surjective g
    rw [member μ hm cop, MonoidHom.mem_ker, funext_iff]
    exact forall_congr' fun i => by rw [eq]; exact (QuotientGroup.eq_one_iff (N := N.subgroupOf (P i)) (x i)).symm
  exact ⟨(QuotientGroup.quotientMulEquivOfEq ker).trans
    (QuotientGroup.quotientKerEquivOfSurjective f onto)⟩


include hm cop in
lemma internal (H : Subgroup G) :
    ∃ e : (∀ i, H.subgroupOf (P i)) ≃* H,
      ∀ x, (e x : G) = μ (fun i => (x i).val) := by
  let f : (∀ i, H.subgroupOf (P i)) →* H := MonoidHom.mk'
    (fun x => ⟨μ (fun i => (x i).val), (member μ hm cop H _).mpr fun i => (x i).property⟩)
    (fun x y => Subtype.ext (map_mul μ (fun i => (x i).val) (fun i => (y i).val)))
  refine ⟨MulEquiv.ofBijective f ⟨?_,?_⟩, fun x => rfl⟩
  · intro x y he
    have h : (fun i => (x i).val) = fun i => (y i).val :=
      μ.injective (congrArg Subtype.val he)
    exact funext fun i => Subtype.ext (congrFun h i)
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := μ.surjective y
    exact ⟨fun i => ⟨x i,(member μ hm cop H _).mp hy i⟩,rfl⟩

open Arche.Lessons.Astra.NilpotentCentralSeries1.Products (lower)

/-- The multiplication isomorphism records existence and uniqueness simultaneously.
For a subgroup H, its intersection with P i is viewed inside either factor. -/
theorem certificate [Group.IsNilpotent G] (p : Fin k → ℕ) (inj : Function.Injective p)
    (hp : Set.range p = {q | q.Prime ∧ q ∣ Nat.card G}) (S : ∀ i, Sylow (p i) G) :
    let A := fun i => (S i : Subgroup G)
    ∃ e : (∀ i, A i) ≃* G,
      (∀ x, e x = (List.ofFn fun i => (x i : G)).prod) ∧
      (∀ i j, i ≠ j → ∀ x ∈ A i, ∀ y ∈ A j, x * y = y * x) ∧
      (∀ x, orderOf (e x) = ∏ i, orderOf (x i) ∧ ∀ i, ∃ n : ℕ, e x ^ n = (x i : G)) ∧
      (∀ H : Subgroup G, ∃ f : (∀ i, H.subgroupOf (A i)) ≃* H,
        ∀ x, (f x : G) = e (fun i => (x i).val)) ∧
      (∀ (H : Subgroup G) i, Subsingleton (Sylow (p i) H) ∧ ∃ T : Sylow (p i) H,
        T.toSubgroup = (A i).subgroupOf H) ∧
      (∃ E : Subgroup G ≃o (∀ i, Subgroup (A i)),
        (∀ H i, E H i = H.subgroupOf (A i)) ∧ (∀ B, E.symm B = assemble e B)) ∧
      (∀ H : Subgroup G, H.Normal ↔ ∀ i, (H.subgroupOf (A i)).Normal) ∧
      (∀ (N : Subgroup G) [N.Normal], Nonempty ((G ⧸ N) ≃*
        (∀ i, (A i) ⧸ (N.subgroupOf (A i))))) ∧
      assemble e (fun i => center (A i)) = center G ∧
      assemble e (fun i => _root_.commutator (A i)) = _root_.commutator G ∧
      (∀ n, assemble e (fun i => lower (A i) n) = lower G n) ∧
      (∀ n, assemble e (fun i => upperCentralSeries (A i) n) = upperCentralSeries G n) ∧
      Group.nilpotencyClass G = Finset.univ.sup (fun i => Group.nilpotencyClass (A i)) := by
  intro A
  have prime (i) : (p i).Prime := (hp.le ⟨i,rfl⟩ : _ ∧ _).1
  have fact (i) : Fact (p i).Prime := ⟨prime i⟩
  have normal (i) : (A i).Normal := by unfold A; infer_instance
  obtain ⟨comm,⟨e,he⟩,_⟩ := normal_sylows_multiply_directly G p inj hp S normal
  have co : Pairwise fun i j => (Nat.card (A i)).Coprime (Nat.card (A j)) := by
    intro i j ne
    obtain ⟨a, ha⟩ := (S i).isPGroup.exists_card_eq
    obtain ⟨b, hb⟩ := (S j).isPGroup.exists_card_eq
    unfold A
    rw [ha,hb]
    exact Nat.coprime_pow_primes a b (prime _) (prime _) (fun h => ne (inj h))
  refine ⟨e,he,comm,elements e he co,internal e he co,?_,
    ⟨correspondence e he co,fun _ _ => rfl,fun _ => rfl⟩,normals e he co,
    fun N [_] => quotients e he co N,Series.series e⟩
  intro H i
  let T : Sylow (p i) H := default
  obtain ⟨Q,hQ⟩ := Sylow.exists_comap_subtype_eq T
  have : Unique (Sylow (p i) G) := Sylow.unique_of_normal (S i) (normal i)
  rw [Subsingleton.elim Q (S i)] at hQ
  have : Unique (Sylow (p i) H) := Sylow.unique_of_normal T inferInstance
  exact ⟨inferInstance,T,hQ.symm⟩

end Arche.Lessons.Astra.NilpotentFiniteCharacterisation1.Primary
