import Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Gluing

noncomputable section
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Variable
open Arche.Lessons.VectorBundles.Shared Arche.Lessons.VectorBundles.Shared.VBundle
open Arche.Lessons.Singular.Chains
open Arche.Lessons.CharacteristicClasses.Relative
open Arche.Lessons.CharacteristicClasses.Power
open Function Classes Gluing
variable {R K X Y : Type} [CommRing R] [RCLike K] [TopologicalSpace X] [TopologicalSpace Y]
  {d k l : ℕ}

structure ConstantRule (K R : Type) [RCLike K] [CommRing R] (d : ℕ) where
  apply : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X) (k : ℕ), E.HasRank k → Coeff R X d
  iso : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {E F : VBundle.{0,0} K X} {k : ℕ} (h : E.HasRank k) (h' : F.HasRank k), Isom E F →
    apply E k h = apply F k h'
  natural : ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y,X))
    (E : VBundle.{0,0} K X) (k : ℕ) (h : E.HasRank k),
    apply (E.pull f) k (h.pull f) = pullCoeff f (apply E k h)
  sum : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E F : VBundle.{0,0} K X) (k l : ℕ) (h : E.HasRank k) (g : F.HasRank l)
    (s : (E.sum F).HasRank (k+l)), apply (E.sum F) (k+l) s = convolution (apply E k h) (apply F l g)
  finite : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X) (k : ℕ) (h : E.HasRank k), ∀ n, k < n → apply E k h n = 0
structure VariableRule (K R : Type) [RCLike K] [CommRing R] (d : ℕ) where
  apply : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X],
    VBundle.{0,0} K X → Coeff R X d
  iso : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {A B : VBundle.{0,0} K X},
    Isom A B → apply A = apply B
  natural : ∀ {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(Y,X)) (A : VBundle.{0,0} K X),
    apply (A.pull f) = pullCoeff f (apply A)
  sum : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (A B : VBundle.{0,0} K X),
    apply (A.sum B) = convolution (apply A) (apply B)
  finite : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (E : VBundle.{0,0} K X), ∃ k : ℕ, ∀ n, k < n → apply E n = 0

lemma pull_sum (E F : VBundle.{0,0} K X) (f : C(Y,X)) :
    Isom ((E.sum F).pull f) ((E.pull f).sum (F.pull f)) := by
  refine ⟨⟨fun x => LinearEquiv.refl K _,?_,?_⟩⟩
  · have h := pull_continuous_iff (E := E.sum F) (h := f) |>.mp continuous_id
    have g := sum_continuous_iff.mp h.2
    exact sum_continuous_iff.mpr ⟨pull_continuous_iff.mpr ⟨h.1,g.1⟩,
      pull_continuous_iff.mpr ⟨h.1,g.2⟩⟩
  have h := sum_continuous_iff (E := E.pull f) (F := F.pull f) |>.mp continuous_id
  exact pull_continuous_iff.mpr ⟨(pull_continuous_iff.mp h.1).1,sum_continuous_iff.mpr
    ⟨(pull_continuous_iff.mp h.1).2,(pull_continuous_iff.mp h.2).2⟩⟩

lemma pull_conv (f : C(Y,X)) (a b : Coeff R X d) :
    pullCoeff f (convolution a b) = convolution (pullCoeff f a) (pullCoeff f b) := by
  funext n
  simp only [pullCoeff,convolution,map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  unfold pair
  split
  · exact pul_ab _ _ _ _
  exact map_zero _

lemma pull_comp (f : C(Y,X)) {Z : Type} [TopologicalSpace Z] (g : C(Z,Y)) (a : Coeff R X d) :
    pullCoeff g (pullCoeff f a) = pullCoeff (f.comp g) a :=
  funext fun _ => pul_comp _ _ _

variable [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
variable (u : ConstantRule K R d)

instance rankCompact (E : VBundle.{0,0} K X) (k : ℕ) : CompactSpace (ranks E k) :=
  isCompact_iff_compactSpace.mp (rank_clopen E k).1.isCompact

def piece (E : VBundle.{0,0} K X) (k : ℕ) : Coeff R (ranks E k) d :=
  u.apply _ k (rank_piece E k)

def assembled (E : VBundle.{0,0} K X) : Coeff R X d :=
  (glue _ (rank_clopen E) (rank_cover E) (rank_disjoint E) (piece u E)).choose

lemma restrict (E : VBundle.{0,0} K X) (k : ℕ) :
    pullCoeff (val (ranks E k)) (assembled u E) = piece u E k :=
  (glue _ (rank_clopen E) (rank_cover E) (rank_disjoint E) (piece u E)).choose_spec.1 k

lemma on_map (E : VBundle.{0,0} K X) (f : C(Y,X)) (h : (E.pull f).HasRank k) :
    pullCoeff f (assembled u E) = u.apply (E.pull f) k h := by
  let g : C(Y,ranks E k) := ⟨fun x => ⟨f x,h x⟩,by fun_prop⟩
  let j := val (ranks E k)
  have hi : Isom ((E.pull j).pull g) (E.pull f) := ⟨(pullComp E j g).symm⟩
  calc
    _ = pullCoeff g (pullCoeff j (assembled u E)) := (pull_comp j g _).symm
    _ = _ := by
      unfold j
      rw [restrict,piece,← u.natural]
      exact u.iso _ _ hi

omit [T2Space X] in
lemma checkRanks (E : VBundle.{0,0} K X) {a b : Coeff R X d}
    (h : ∀ k, pullCoeff (val (ranks E k)) a = pullCoeff (val (ranks E k)) b) : a = b :=
  (glue _ (rank_clopen E) (rank_cover E) (rank_disjoint E)
    (fun k => pullCoeff (val (ranks E k)) b)).unique h (fun _ => rfl)

lemma iso {E F : VBundle.{0,0} K X} (eq : Isom E F) : assembled u E = assembled u F := by
  apply checkRanks E
  intro k
  have e := eq.pull (val (ranks E k))
  have h := rank_piece E k
  rw [on_map u E _ h,on_map u F _ (e.hasRank h)]
  exact u.iso _ _ e

lemma natural (f : C(Y,X)) (E : VBundle.{0,0} K X) :
    assembled u (E.pull f) = pullCoeff f (assembled u E) := by
  apply checkRanks (E.pull f)
  intro k
  have h := rank_piece (E.pull f) k
  have e : Isom (E.pull (f.comp (val (ranks (E.pull f) k)))) ((E.pull f).pull (val (ranks (E.pull f) k))) :=
    ⟨pullComp _ _ _⟩
  rw [on_map u _ _ h,pull_comp,on_map u _ _ (e.symm.hasRank h)]
  exact u.iso _ _ e.symm

lemma constant (E : VBundle.{0,0} K X) (h : E.HasRank k) : assembled u E = u.apply E k h := by
  rw [← Classes.pull_id' (assembled u E),on_map u E _ (h.pull _)]
  exact u.iso _ _ ⟨pullId _⟩

lemma sumMap (E F : VBundle.{0,0} K X) (f : C(Y,X))
    (h : (E.pull f).HasRank k) (g : (F.pull f).HasRank l) :
    pullCoeff f (assembled u (E.sum F)) =
      pullCoeff f (convolution (assembled u E) (assembled u F)) := by
  have hs : ((E.pull f).sum (F.pull f)).HasRank (k+l) := by
    intro y
    change Module.finrank K ((E.pull f).Fib y × (F.pull f).Fib y) = _
    rw [Module.finrank_prod,h y,g y]
  rw [← natural,iso u (pull_sum E F f),constant u _ hs,pull_conv,on_map u E _ h,on_map u F _ g]
  exact u.sum _ _ _ _ _ _ _

lemma sum (E F : VBundle.{0,0} K X) :
    assembled u (E.sum F) = convolution (assembled u E) (assembled u F) := by
  apply checkRanks E
  intro k
  let j := val (ranks E k)
  apply checkRanks (F.pull j)
  intro l
  let i := val (ranks (F.pull j) l)
  have hh : (E.pull (j.comp i)).HasRank k := fun x => (rank_piece E k) (i x)
  have gg : (F.pull (j.comp i)).HasRank l := rank_piece (F.pull j) l
  rw [pull_comp,pull_comp]
  exact sumMap u E F _ hh gg

lemma finite (E : VBundle.{0,0} K X) : ∃ k, ∀ n, k < n → assembled u E n = 0 := by
  obtain ⟨m,hm⟩ := (finite_ranks E).bddAbove
  refine ⟨m,fun n hn => ?_⟩
  apply (glueDegree (ranks E) (rank_clopen E) (rank_cover E) (rank_disjoint E)
    (fun i => (0 : HC R (ranks E i) ∅ (d*n)))).unique _ (fun _ => map_zero _)
  intro i
  change pullCoeff _ _ n = 0
  rw [restrict,piece]
  by_cases h : Nonempty (ranks E i)
  · obtain ⟨x,hx⟩ := h
    have le : i ≤ m := hm ⟨x,hx⟩
    exact u.finite _ _ _ n (le.trans_lt hn)
  have : IsEmpty (ranks E i) := not_nonempty_iff.mp h
  exact Arche.Lessons.CharacteristicClasses.ProductPS.empty_zero _

def extend : VariableRule K R d where
  apply := assembled u
  iso := iso u
  natural := natural u
  sum := sum u
  finite := finite u

lemma extend_eq (E : VBundle.{0,0} K X) (h : E.HasRank k) :
    (extend u).apply E = u.apply E k h := constant u _ h

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Variable
