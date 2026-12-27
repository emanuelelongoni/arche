import Mathlib
import Arche.Lessons.KTheory.Sphere

noncomputable section
open Matrix Set Topology unitInterval
namespace Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Bott
open Arche.Lessons.VectorBundles Arche.Lessons.VectorBundles.Shared
  Arche.Lessons.VectorBundles.Shared.VBundle Arche.Lessons.VectorBundles.Cocycles
  Arche.Lessons.VectorBundles.Clutching Arche.Lessons.KTheory.Shared
  Arche.Lessons.KTheory.Ring Arche.Lessons.KTheory.Maps Arche.Lessons.KTheory.Sphere

variable {n k : ℕ}

local instance compactS (n : ℕ) : CompactSpace (Sph n) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere _ _)

abbrev Loop (n k : ℕ) := C(Equator n, GL (Fin k) ℂ)
def northPole (n : ℕ) : Sph n := (pole n true).1
abbrev Red (n : ℕ) := ↥(reduced (northPole n))

lemma rank (g : Loop n k) : (clutch g).HasRank k := fun x =>
  (cover_U x).elim fun b hb => (clutchFrames g b).finrank_eq hb

lemma rank_all (hn : 1 ≤ n) (E : Bun (Sph n)) :
    E.HasRank (Module.finrank ℂ (E.Fib (northPole n))) := by
  have hl : IsLocallyConstant fun x => Module.finrank ℂ (E.Fib x) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      obtain ⟨U, hU, hx, d, ⟨φ⟩⟩ := E.exists_frame x
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [φ.finrank_eq hy, φ.finrank_eq hx]
  have : PreconnectedSpace (Sph n) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
                               exact_mod_cast (show 1 < n + 1 by omega)) _ _)
  exact fun x => hl.apply_eq_of_preconnectedSpace x (northPole n)

private lemma frames {E : Bun (Sph n)} (φ : ∀ b, E.FrameOn (U n b) k)
    (g : Loop n k) (h : ∀ x (hp : x ∈ U n true) (hm : x ∈ U n false) v,
      (φ false).equiv ⟨x, hm⟩ v = (φ true).equiv ⟨x, hp⟩ ((g (r n ⟨x, hp, hm⟩)).1 *ᵥ v)) :
    Isom E (clutch g) :=
  isom_of_same isOpen_U cover_U (belongs_two (γ := g.comp (r n)) h) (clutch_belongs g)

private def tf (n k : ℕ) (b : Bool) : (triv (Sph n) k).FrameOn (U n b) k :=
  (trivialFrame ℂ (Sph n) k).restrict (subset_univ _)

lemma trivial_glue (n k : ℕ) :
    Isom (triv (Sph n) k) (clutch (ContinuousMap.const (Equator n) (1 : GL (Fin k) ℂ))) :=
  frames (tf n k) _ fun _ _ _ v => by
    change v = (1 : Matrix (Fin k) (Fin k) ℂ) *ᵥ v
    rw [one_mulVec]

private lemma exists_up (g : Loop n k) :
    ∃ s : Loop n (k+1), ∀ x, (s x).1 = dsum (g x).1 1 :=
  exists_toGL (((Units.continuous_val.comp g.continuous).matrix_fromBlocks continuous_const
    continuous_const continuous_const).matrix_reindex _ _) fun x => by
      rw [isUnit_iff_isUnit_det]
      change IsUnit (dsum (g x).1 (1 : Matrix (Fin 1) (Fin 1) ℂ)).det
      rw [det_dsum,det_one,mul_one]
      exact (isUnit_iff_isUnit_det _).1 (g x).isUnit

def up (g : Loop n k) : Loop n (k+1) := (exists_up g).choose

lemma up_spec (g : Loop n k) (x : Equator n) : (up g x).1 = dsum (g x).1 1 :=
  (exists_up g).choose_spec x

lemma up_bundle (g : Loop n k) :
    Isom ((clutch g).sum (triv (Sph n) 1)) (clutch (up g)) :=
  frames (fun b => sumFrame (clutchFrames g b) (tf n 1 b)) _ fun x hp hm v => by
    refine Prod.ext ?_ ?_
    · change (clutchFrames g false).equiv ⟨x, hm⟩ (appendL ℂ _ _ v).1 =
        (clutchFrames g true).equiv ⟨x, hp⟩ (appendL ℂ _ _ ((up g (r n ⟨x, hp, hm⟩)).1 *ᵥ v)).1
      rw [up_spec, appendL_dsum, clutch_spec g x hp hm]
    · change (appendL ℂ k 1 v).2 = (appendL ℂ k 1 ((up g (r n ⟨x,hp,hm⟩)).1 *ᵥ v)).2
      rw [up_spec,appendL_dsum,one_mulVec]

structure Data (n : ℕ) where
  size : ℕ
  pos : 0 < size
  g : Loop n size

def Data.next (d : Data n) : Data n := ⟨d.size + 1, Nat.succ_pos _, up d.g⟩
def Data.pad (d : Data n) : ℕ → Data n
  | 0 => d
  | a+1 => (d.pad a).next

def Data.value (d : Data n) : Red n :=
  ⟨cls (clutch d.g) - cls (triv (Sph n) d.size), by
    rw [mem_reduced,map_sub,rankAt_cls,rankAt_cls,rank d.g _,trivial_hasRank _ _,sub_self]⟩

inductive Step (n : ℕ) : Data n → Data n → Prop where
  | hom {k : ℕ} {g h : Loop n k} (hk : 0 < k) (hh : g.Homotopic h) :
      Step n ⟨k,hk,g⟩ ⟨k,hk,h⟩
  | add (d : Data n) : Step n d d.next

abbrev Stable (n : ℕ) := Quot (Step n)
def stable (d : Data n) : Stable n := Quot.mk _ d

lemma next_eq (d : Data n) : d.next.value = d.value := by
  apply Subtype.ext
  change cls (clutch (up d.g)) - cls (triv (Sph n) (d.size+1)) = _
  rw [← cls_isom (up_bundle d.g),← cls_isom (trivSum d.size 1),cls_sum,cls_sum,
    add_sub_add_right_eq_sub]
  rfl

def classify (n : ℕ) : Stable n → Red n :=
  Quot.lift Data.value (by
    intro d e h
    cases h with
    | hom hk hh => exact Subtype.ext (congrArg (· - _) (cls_isom (isom_of_homotopic hh)))
    | add d => exact (next_eq d).symm)

lemma pad_eq (d : Data n) (a : ℕ) : stable (d.pad a) = stable d := by
  induction a with
  | zero => rfl
  | succ a ih => exact (Quot.sound (Step.add (d.pad a))).symm.trans ih

lemma pad_bundle (d : Data n) (a : ℕ) :
    Isom (clutch (d.pad a).g) ((clutch d.g).sum (triv (Sph n) a)) := by
  induction a with
  | zero => exact (zeroSum _).symm.trans ⟨sumComm _ _⟩
  | succ a ih =>
    exact (up_bundle (d.pad a).g).symm.trans ((ih.sum (Isom.refl _)).trans
      ((show Isom _ _ from ⟨sumAssoc _ _ _⟩).trans ((Isom.refl _).sum (trivSum _ _))))

lemma equal_clutch {d e : Data n} (h : Isom (clutch d.g) (clutch e.g)) :
    stable d = stable e := by
  rcases d with ⟨k,hk,g⟩
  rcases e with ⟨l,hl,f⟩
  change Isom (clutch g) (clutch f) at h
  have eq := (rank f (northPole n)).symm.trans (h.hasRank (rank g) (northPole n))
  subst l
  exact Quot.sound (.hom hk (homotopic_of_isom h))

lemma classify_injective (n : ℕ) : Function.Injective (classify n) := by
  intro x y
  induction x using Quot.inductionOn with
  | _ d =>
    induction y using Quot.inductionOn with
    | _ e =>
      intro h
      have eq := congrArg Subtype.val h
      change cls (clutch d.g) - cls (triv _ d.size) =
        cls (clutch e.g) - cls (triv _ e.size) at eq
      rw [sub_eq_sub_iff_add_eq_add,← cls_sum,← cls_sum] at eq
      obtain ⟨m,hm⟩ := cls_eq_iff.mp eq
      have assoc (u v : Data n) : Isom (clutch (u.pad (v.size + m)).g)
          (((clutch u.g).sum (triv (Sph n) v.size)).sum (triv (Sph n) m)) :=
        (pad_bundle _ _).trans (((Isom.refl _).sum (trivSum _ _).symm).trans
          ⟨(sumAssoc _ _ _).symm⟩)
      exact (pad_eq d (e.size+m)).symm.trans ((equal_clutch ((assoc d e).trans
        (hm.trans (assoc e d).symm))).trans (pad_eq _ _))

lemma classify_surjective (hn : 1 ≤ n) : Function.Surjective (classify n) := by
  rintro ⟨ξ,hξ⟩
  obtain ⟨E,hE⟩ := exists_reduced hξ
  let k := Module.finrank ℂ (E.Fib (northPole n))
  have hr : (E.sum (triv (Sph n) 1)).HasRank (k+1) := fun x => by
    change Module.finrank ℂ (E.Fib x × (triv (Sph n) 1).Fib x) = _
    rw [Module.finrank_prod,rank_all hn E x,trivial_hasRank 1 x]
  obtain ⟨g,hg⟩ := exists_clutch _ hr
  refine ⟨stable ⟨k+1,Nat.succ_pos _,g⟩,Subtype.ext ?_⟩
  change cls (clutch g) - cls (triv (Sph n) (k+1)) = ξ
  rw [← cls_isom hg,← cls_isom (trivSum k 1),cls_sum,cls_sum,add_sub_add_right_eq_sub,hE]

theorem classification (hn : 1 ≤ n) : Function.Bijective (classify n) :=
  ⟨classify_injective n, classify_surjective hn⟩

lemma stable_one (n k : ℕ) (hk : 0 < k) :
    classify n (stable ⟨k,hk,ContinuousMap.const _ 1⟩) = 0 := by
  apply Subtype.ext
  change cls _ - cls (triv (Sph n) k) = 0
  rw [← cls_isom (trivial_glue n k),sub_self]

lemma finite_eq : Finite (Equator 1) := by
  let f : Equator 1 → Bool := fun x => decide (x.1.1 0 = 1)
  have dich (x : Equator 1) : x.1.1 0 = 1 ∨ x.1.1 0 = -1 := by
    have h : ∑ i, x.1.1 i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.1 x.1.2,one_pow]
    rw [Fin.sum_univ_two,show x.1.1 1 = 0 from x.2] at h
    exact sq_eq_one_iff.mp (by simpa using h)
  apply Finite.of_injective f
  intro x y he
  have eq : x.1.1 0 = 1 ↔ y.1.1 0 = 1 := by simpa [f] using he
  apply Subtype.ext
  apply Subtype.ext
  ext i
  fin_cases i
  · grind
  · exact x.2.trans y.2.symm

lemma null_one (g : Loop 1 k) : g.Homotopic (ContinuousMap.const _ 1) := by
  have := finite_eq
  have : DiscreteTopology (Equator 1) := discreteTopology_iff_forall_isClosed.mpr (·.toFinite.isClosed)
  let γ := fun x => (joined_one (g x)).some
  exact ⟨⟨⟨fun p => γ p.2 p.1,continuous_prod_of_discrete_right.mpr fun x =>
    (γ x).continuous⟩,fun x => (γ x).source,fun x => (γ x).target⟩⟩

lemma circle : Subsingleton (Red 1) := by
  have zero (x : Red 1) : x = 0 := by
    obtain ⟨d,rfl⟩ := classify_surjective (show 1 ≤ 1 by decide) x
    induction d using Quot.inductionOn with
    | _ d =>
      change classify 1 (stable d) = 0
      exact (congrArg (classify 1) (Quot.sound (Step.hom d.pos (null_one d.g)))).trans
        (stable_one _ _ _)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

def south : Sph 0 := (pole 0 false).1

lemma points (x : Sph 0) : x = northPole 0 ∨ x = south := by
  have h : ∑ i, x.1 i ^ 2 = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq,mem_sphere_zero_iff_norm.1 x.2,one_pow]
  rw [Fin.sum_univ_one] at h
  rcases sq_eq_one_iff.mp h with h|h
  · left; apply Subtype.ext; ext i; fin_cases i; simpa [northPole,pole,comb,sgn] using h
  · right; apply Subtype.ext; ext i; fin_cases i; simpa [south,pole,comb,sgn] using h

local instance discreteZero : DiscreteTopology (Sph 0) := by
  have : Finite (Sph 0) := Finite.of_surjective (fun b : Bool => (pole 0 b).1)
    (fun x => (points x).elim (fun h => ⟨true,h.symm⟩) (fun h => ⟨false,h.symm⟩))
  infer_instance

private def discreteAtlas (d : Sph 0 → ℕ) : Atlas ℂ (fun x => Fin (d x) → ℂ) ℕ where
  U i := {x | d x = i}
  isOpen _ := isOpen_discrete _
  cover x := ⟨d x,rfl⟩
  k i := i
  e i x := by
    change (Fin i → ℂ) ≃ₗ[ℂ] (Fin (d x) → ℂ)
    rw [show d x = i from x.2]
  trans i j := by
    by_cases he : i = j
    · subst j; exact ⟨fun _ => 1,continuous_const,fun x v => by rw [one_mulVec]⟩
    · exact ⟨fun _ => 0,continuous_const,fun x _ => False.elim
        (he ((show d x = i from x.2.1).symm.trans x.2.2))⟩

private lemma discrete_iso (E F : Bun (Sph 0))
    (h : ∀ x, Module.finrank ℂ (E.Fib x) = Module.finrank ℂ (F.Fib x)) : Isom E F := by
  let L := fun x => LinearEquiv.ofFinrankEq _ _ (h x)
  refine ⟨isoOfConst L (fun x => ?_)⟩
  obtain ⟨U,_,hx,k,l,⟨φ⟩,⟨ψ⟩⟩ := exists_frames E F x
  have sub : {x} ⊆ U := singleton_subset_iff.mpr hx
  let f := φ.restrict sub
  let g := ψ.restrict sub
  let y : ({x} : Set (Sph 0)) := ⟨x,rfl⟩
  refine ⟨{x},isOpen_discrete _,rfl,k,l,f,g,
    (((f.equiv y).trans (L x)).trans (g.equiv y).symm).toLinearMap,?_⟩
  intro z v
  obtain rfl := Subsingleton.elim y z
  exact (g.equiv _).apply_symm_apply _ |>.symm

def evaluate : KRing (Sph 0) →+ ℤ × ℤ :=
  (rankAt (northPole 0)).toAddMonoidHom.prod (rankAt south).toAddMonoidHom

lemma evaluate_injective : Function.Injective evaluate := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨E,F,rfl⟩ := diff_surjective x
  rw [diff_eq_sub,map_sub,sub_eq_zero] at hx
  have h : Isom E F := by
    apply discrete_iso
    intro y
    have a : rankAt y (cls E) = rankAt y (cls F) := by
      rcases points y with rfl|rfl
      · exact congrArg Prod.fst hx
      · exact congrArg Prod.snd hx
    rwa [rankAt_cls,rankAt_cls,Nat.cast_inj] at a
  rw [diff_eq_sub,cls_isom h,sub_self]

lemma evaluate_surjective : Function.Surjective evaluate := by
  classical
  have sep : northPole 0 ≠ south := by
    intro e
    have t := congrArg (fun x : Sph 0 => x.1 0) e
    norm_num [northPole,south,pole,comb,sgn] at t
  have gen (d : Sph 0 → ℕ) : evaluate (cls (discreteAtlas d).bundle) =
      ((d (northPole 0) : ℤ),(d south : ℤ)) := by
    change (rankAt (northPole 0) (cls (discreteAtlas d).bundle),rankAt south (cls (discreteAtlas d).bundle)) = _
    rw [rankAt_cls,rankAt_cls]
    simp [Atlas.bundle]
    exact ⟨Module.finrank_fin_fun ℂ,Module.finrank_fin_fun ℂ⟩
  rintro ⟨a,b⟩
  refine ⟨a • cls (discreteAtlas (fun x => if x = northPole 0 then 1 else 0)).bundle +
    b • cls (discreteAtlas (fun x => if x = south then 1 else 0)).bundle,?_⟩
  rw [map_add,map_zsmul,map_zsmul,gen,gen]
  simp [sep,Ne.symm sep]

lemma zero_sphere : Nonempty (Red 0 ≃+ ℤ) := by
  let f : Red 0 →+ ℤ := (rankAt south).toAddMonoidHom.comp (reduced (northPole 0)).toAddSubgroup.subtype
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b h
    exact Subtype.ext (evaluate_injective (Prod.ext
      ((mem_reduced.mp a.2).trans (mem_reduced.mp b.2).symm) h))
  · intro z
    obtain ⟨x,h⟩ := evaluate_surjective (0,z)
    exact ⟨⟨x,mem_reduced.mpr (congrArg Prod.fst h)⟩,congrArg Prod.snd h⟩

/-- Exactly the sphere version of the quoted theorem. -/
def Periodicity : Prop := ∀ n : ℕ, Nonempty (Red n ≃+ Red (n+2))

lemma even_red (per : Periodicity) (hn : Even n) : Nonempty (Red n ≃+ ℤ) := by
  obtain ⟨a,rfl⟩ := hn
  induction a with
  | zero => exact zero_sphere
  | succ a ih =>
    rw [show a+1+(a+1) = a+a+2 by omega]
    exact ⟨(per _).some.symm.trans ih.some⟩

lemma odd_red (per : Periodicity) (hn : Odd n) : Subsingleton (Red n) := by
  obtain ⟨a,rfl⟩ := hn
  induction a with
  | zero => exact circle
  | succ a ih =>
    rw [show 2*(a+1)+1 = 2*a+1+2 by omega]
    exact (per _).some.symm.injective.subsingleton

lemma null_stable (per : Periodicity) (hn : Odd n) (d : Data n) :
    ∃ m, (d.pad m).g.Homotopic (ContinuousMap.const _ 1) := by
  have := odd_red per hn
  have hz : d.value = 0 := Subsingleton.elim _ _
  have eq : cls (clutch d.g) = cls (triv (Sph n) d.size) :=
    sub_eq_zero.mp (congrArg Subtype.val hz)
  obtain ⟨m,hm⟩ := cls_eq_iff.mp eq
  have e : (d.pad m).size = d.size + m := by
    clear hm
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg Nat.succ ih
  refine ⟨m,homotopic_of_isom ((pad_bundle d m).trans (hm.trans
    ((trivSum _ _).trans ?_)))⟩
  rw [← e]
  exact trivial_glue _ _

def classifyEquiv (hn : 1 ≤ n) : Stable n ≃ Red n :=
  Equiv.ofBijective _ (classification hn)

/-- The group operation carried back by the bijection in (a). -/
@[instance_reducible] def stableGroup (hn : 1 ≤ n) : AddCommGroup (Stable n) :=
  (classifyEquiv hn).addCommGroup

theorem bott (per : Periodicity) :
    (∀ n : ℕ, 1 ≤ n → Function.Bijective (classify n)) ∧
    Function.Bijective evaluate ∧
    (∀ n : ℕ, (Even n → Nonempty (Red n ≃+ ℤ)) ∧ (Odd n → Subsingleton (Red n))) ∧
    (∀ n : ℕ, Odd n → ∀ d : Data n, ∃ m, (d.pad m).g.Homotopic (ContinuousMap.const _ 1)) ∧
    (∀ n : ℕ, ∀ hn : 1 ≤ n, Even n → letI := stableGroup hn; Nonempty (Stable n ≃+ ℤ)) := by
  refine ⟨fun _ => classification,⟨evaluate_injective,evaluate_surjective⟩,
    fun _ => ⟨even_red per,odd_red per⟩,fun _ => null_stable per,?_⟩
  intro n hn he
  let := stableGroup hn
  exact ⟨(classifyEquiv hn).addEquiv.trans (even_red per he).some⟩

end Arche.Lessons.Astra.TopBundlesLTopologyCategories1.Bott
