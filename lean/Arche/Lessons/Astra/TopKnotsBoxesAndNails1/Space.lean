import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Arcs
import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Cross
import Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Flat
noncomputable section
open Set Topology
open scoped unitInterval
namespace Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Space
open Flat _root_.Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Cross

def Contracts (K D : Set Flat.Space) :=
  ∃ (H : I × K → Flat.Space) (q : Flat.Space), Continuous H ∧
    (∀ x, H (0,x) = x.val) ∧ (∀ x, H (1,x) = q) ∧ ∀ t, H t ∉ D

def Split (K D : Set Flat.Space) :=
  ∃ (g : Flat.Space ≃ₜ Flat.Space) (U : Set Flat.Space),
    Convex ℝ U ∧ (∀ x ∈ K, g x ∈ U) ∧ ∀ x ∈ D, g x ∉ U

lemma of_split {K D : Set Flat.Space} (hk : K.Nonempty) (hs : Split K D) : Contracts K D := by
  obtain ⟨g,U,hU,ha,hb⟩ := hs
  obtain ⟨p,hp⟩ := hk
  let H := fun t : I × K => (1 - (t.1:ℝ)) • g t.2.val + (t.1:ℝ) • g p
  refine ⟨fun t => g.symm (H t),p,by unfold H; fun_prop,
    fun x => by simp [H], fun x => by simp [H], ?_⟩
  intro t ht
  apply hb _ ht
  rw [Homeomorph.apply_symm_apply]
  exact hU (ha _ t.2.property) (ha _ hp) (sub_nonneg.mpr t.1.2.2) t.1.2.1 (by ring)

variable {a b c : ℂ} {d R : ℝ} {f g h : ℂ → ℝ}

def Above (a b : ℂ) (R : ℝ) (f g : ℂ → ℝ) :=
  ∀ x ∈ circle a R, x ∈ circle b R → g x < f x

def Result (K L M : Set Flat.Space) :=
  (∃ m, Motion m ∧ (∀ x ∈ K, (m 1 x).2 = 1) ∧ (∀ x ∈ L, (m 1 x).2 = -1)) ∧
    ¬ Contracts M (K ∪ L) ∧ ¬ Split M (K ∪ L)

theorem triple (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hca : ‖c-a‖ = d) (hcb : ‖c-b‖ = d) (hab : ‖a-b‖ = d)
    (hf : ContinuousOn f (circle a R)) (hg : ContinuousOn g (circle b R))
    (hh : ContinuousOn h (circle c R))
    (fg : Above a b R f g) (gh : Above b c R g h) (ha : Above c a R h f) :
    Result (ringAt a R f) (ringAt b R g) (ringAt c R h) := by
  obtain ⟨l⟩ := levels (closed _ _) (closed _ _) hf hg fg
  obtain ⟨r,cr,rc,rj,rs,ra,rb⟩ := Arcs.arcs c a b d R hd hr hca hcb hab
  refine ⟨⟨motion l,moves l,fun x hx => (Flat.top l x hx.1).1.mpr hx.2,
    fun x hx => (Flat.bot l x hx.1).1.mpr hx.2⟩, ?_⟩
  let k (i : Fin 4) (t : I) : ↥(ringAt c R h) := ⟨(r i t,h (r i t)),rc i t,rfl⟩
  have ck (i) : Continuous (k i) :=
    ((cr i).prodMk (hh.comp_continuous (cr i) (rc i))).subtype_mk _
  suffices hn : ¬ Contracts (ringAt c R h) (ringAt a R f ∪ ringAt b R g) from
    ⟨hn,fun hs => hn (of_split ⟨_,(k 0 0).property⟩ hs)⟩
  rintro ⟨H,q,ch,h0,h1,out⟩
  let code (y : Flat.Space) : Point :=
    ⟨R - ‖y.1 - a‖,R - ‖y.1 - b‖,(motion l 1 y).2⟩
  let x := fun (i : Fin 4) (t : Sq) => H (t.2,k i t.1)
  let F := fun i t => code (x i t)
  have cx (i) : Continuous (x i) := ch.comp (continuous_snd.prodMk ((ck i).comp continuous_fst))
  apply obstruction F
  · intro i
    have ci := cx i
    refine ⟨by simp only [F,code]; fun_prop,by simp only [F,code]; fun_prop,
      continuous_snd.comp ((motion l 1).continuous.comp ci),?_⟩
    intro t
    constructor
    · apply or_iff_not_imp_left.mpr
      intro e
      have he : (x i t).1 ∈ circle a R := (sub_eq_zero.mp (not_not.mp e)).symm
      exact fun hz => out _ (Or.inl ⟨he,(Flat.top l _ he).1.mp hz⟩)
    · apply or_iff_not_imp_left.mpr
      intro e
      have he : (x i t).1 ∈ circle b R := (sub_eq_zero.mp (not_not.mp e)).symm
      exact fun hz => out _ (Or.inr ⟨he,(Flat.bot l _ he).1.mp hz⟩)
  · intro i t
    simp only [F,x,h0,k]
    constructor
    · simpa [code,inA,sub_nonneg,sub_nonpos] using ra i t
    · simpa [code,inB,sub_nonneg,sub_nonpos] using rb i t
    · intro e
      have he : r i t ∈ circle a R := (sub_eq_zero.mp e).symm
      exact (Flat.top l (r i t,h (r i t)) he).2.mpr (ha _ (rc i t) he)
    · intro e
      have he : r i t ∈ circle b R := (sub_eq_zero.mp e).symm
      exact (Flat.bot l (r i t,h (r i t)) he).2.mpr (gh _ he (rc i t))
  · intro i
    have e := rs i; simp only [F,x,h0,k,code,sub_eq_zero]; split at * <;> grind
  · intro i t
    simp [F,x,k,rj]
  · intro i t
    simp [F,x,h1]


theorem certificate (hd : 0 < d) (hr : d < Real.sqrt 3 * R)
    (hca : ‖c-a‖ = d) (hcb : ‖c-b‖ = d) (hab : ‖a-b‖ = d)
    (hf : ContinuousOn f (circle a R)) (hg : ContinuousOn g (circle b R))
    (hh : ContinuousOn h (circle c R))
    (fg : Above a b R f g) (gh : Above b c R g h) (ha : Above c a R h f) :
    Result (ringAt a R f) (ringAt b R g) (ringAt c R h) ∧
    Result (ringAt b R g) (ringAt c R h) (ringAt a R f) ∧
    Result (ringAt c R h) (ringAt a R f) (ringAt b R g) :=
  ⟨triple hd hr hca hcb hab hf hg hh fg gh ha,
   triple hd hr hab ((norm_sub_rev _ _).trans hca) ((norm_sub_rev _ _).trans hcb) hg hh hf gh ha fg,
   triple hd hr ((norm_sub_rev _ _).trans hcb) ((norm_sub_rev _ _).trans hab) hca hh hf hg ha fg gh⟩

end Arche.Lessons.Astra.TopKnotsBoxesAndNails1.Space

