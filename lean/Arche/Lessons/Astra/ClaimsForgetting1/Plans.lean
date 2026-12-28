import Mathlib
namespace Arche.Lessons.Astra.ClaimsForgetting1.Plans
open LowerSet
noncomputable section
variable {J K : Type*} [PartialOrder J] [PartialOrder K]

lemma one {L : Type*} [Lattice L] [OrderBot L] [Finite L] (s : L) :
    (∃! t, t ⋖ s) ↔ SupIrred s := by
  constructor
  · rintro ⟨t,ht,uniq⟩
    have below {a} (h : a < s) : a ≤ t := by
      obtain ⟨b,hb,ab⟩ := exists_covBy_le_of_gt h
      exact ab.trans_eq (uniq b hb)
    refine ⟨fun h => ht.1.not_ge (h ht.1.le),?_⟩
    intro a b eq
    by_contra! h
    exact ht.1.not_ge (eq ▸ sup_le
      (below ((le_sup_left.trans_eq eq).lt_of_ne h.1))
      (below ((le_sup_right.trans_eq eq).lt_of_ne h.2)))
  · intro h
    obtain ⟨t,ht,_⟩ := exists_covBy_le_of_gt (bot_lt_iff_ne_bot.mpr h.ne_bot)
    refine ⟨t,ht,fun u hu => ?_⟩
    have lt : t ⊔ u < s := (sup_le ht.1.le hu.1.le).lt_of_ne
      (fun e => (h.2 e).elim ht.1.ne hu.1.ne)
    have a : t = t ⊔ u := le_sup_left.eq_or_lt.resolve_right (fun k => ht.2 k lt)
    have b : u = t ⊔ u := le_sup_right.eq_or_lt.resolve_right (fun k => hu.2 k lt)
    exact b.trans a.symm

/-- Recover the jobs as the states with one immediate predecessor. -/
theorem recover (J : Type*) [PartialOrder J] [Finite J] :
    ∃ e : J ≃o {s : LowerSet J // ∃! t, t ⋖ s}, ∀ j, (e j).val = Iic j := by
  let f : J ↪o {s : LowerSet J // ∃! t, t ⋖ s} :=
    { toFun := fun j => ⟨Iic j,(one _).mpr (supIrred_Iic _)⟩
      inj' := by simp [Function.Injective]
      map_rel_iff' := by intro a b; exact Iic_le.trans mem_Iic_iff }
  have onto : Function.Surjective f := by
    rintro ⟨s,h⟩
    obtain ⟨j,rfl⟩ := supIrred_iff_of_finite.mp ((one _).mp h)
    exact ⟨j,rfl⟩
  exact ⟨RelIso.ofSurjective f onto,fun _ => rfl⟩

def pre (f : J →o K) : BoundedLatticeHom (LowerSet K) (LowerSet J) where
  toFun T := ⟨f ⁻¹' (T : Set K),fun _ _ h h' => T.lower (f.monotone h) h'⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

/-- The smallest state whose translation contains j is principal. -/
lemma smallest [Finite K] (h : BoundedLatticeHom (LowerSet K) (LowerSet J)) (j : J) :
    ∃ k : K, ∀ T : LowerSet K, j ∈ h T ↔ k ∈ T := by
  let S := {T : LowerSet K | j ∈ h T}
  obtain ⟨U,hU,minU⟩ := S.toFinite.exists_minimal
    (show S.Nonempty from ⟨⊤,by simp [S]⟩)
  have least (T) (hT : j ∈ h T) : U ≤ T := by
    have e : U ⊓ T ∈ S := by
      change j ∈ h (U ⊓ T)
      rw [map_inf]
      exact ⟨hU,hT⟩
    exact (minU e inf_le_left).trans inf_le_right
  have ir : SupIrred U := by
    constructor
    · intro he
      simp [S,isMin_iff_eq_bot.mp he] at hU
    intro A B e
    have mem : j ∈ h U := hU
    rw [← e,map_sup] at mem
    exact Or.imp (fun ha => (le_sup_left.trans_eq e).antisymm (least A ha))
      (fun hb => (le_sup_right.trans_eq e).antisymm (least B hb)) mem
  obtain ⟨k,rfl⟩ := supIrred_iff_of_finite.mp ir
  exact ⟨k,fun T => ⟨fun hj => Iic_le.mp (least T hj),
    fun hk => (show h (Iic k) ≤ h T from inf_eq_left.mp (by rw [← map_inf,inf_eq_left.mpr (Iic_le.mpr hk)])) hU⟩⟩

/-- A translation preserving both binary operations and both bounds is
the preimage map of a unique monotone map. Only K needs to be finite. -/
theorem planMaps (J K : Type*) [PartialOrder J] [PartialOrder K] [Finite K] :
    Function.Bijective (pre (J := J) (K := K)) ∧
    ∀ (f : J →o K) (T : LowerSet K), (pre f T : Set J) = f ⁻¹' (T : Set K) := by
  refine ⟨⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro f g e
    apply OrderHom.ext
    funext j
    have he (T : LowerSet K) : f j ∈ T ↔ g j ∈ T := by
      change j ∈ pre f T ↔ j ∈ pre g T
      rw [e]
    exact le_antisymm ((he (Iic (g j))).mpr le_rfl) ((he (Iic (f j))).mp le_rfl)
  · intro h
    choose f hf using smallest h
    have mono : Monotone f := by
      intro i j ij
      exact (hf i (Iic (f j))).mp ((h _).lower ij ((hf j _).mpr le_rfl))
    exact ⟨⟨f,mono⟩,BoundedLatticeHom.ext (fun T => SetLike.ext (fun j => (hf j T).symm))⟩

end
end Arche.Lessons.Astra.ClaimsForgetting1.Plans
