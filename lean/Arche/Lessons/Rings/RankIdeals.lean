import Mathlib
import Arche.Lessons.Rings.IdealChains

namespace Arche.RankIdeals
open Cardinal Ordinal Module IdealChains
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem smaller {I : TwoSidedIdeal (End K V)} {f g : End K V} (hf : f ∈ I)
    (h : g.rank ≤ f.rank) : g ∈ I := by
  obtain ⟨i,hi⟩ := rank_le_iff_exists_linearMap.mp h
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨t,ht⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr f.range.subtype_injective)
  let a := g.range.subtype.comp (r.comp t)
  let b := s.comp (i.comp g.rangeRestrict)
  have e : a * (f * b) = g := by
    ext x
    have e₁ (y : f.range) : f (s y) = f.range.subtype y :=
      congrArg f.range.subtype (LinearMap.congr_fun hs y)
    have e₂ (y : f.range) : t (f.range.subtype y) = y := LinearMap.congr_fun ht y
    have e₃ (y : g.range) : r (i y) = y := LinearMap.congr_fun hr y
    change g.range.subtype (r (t (f (s (i (g.rangeRestrict x)))))) = g x
    rw [e₁,e₂,e₃]
    rfl
  exact e ▸ I.mul_mem_left a _ (I.mul_mem_right _ b hf)

theorem descending : DCC (End K V) := by
  intro c hc
  let S : Set Cardinal := {d | ∃ n, ∃ f : End K V, f ∉ c n ∧ f.rank = d}
  by_cases ne : S.Nonempty
  · obtain ⟨n,f,hf,eq⟩ := wellFounded_lt.min_mem S ne
    refine ⟨n, fun m hm => le_antisymm (hc hm) ?_⟩
    intro g hg
    by_contra ng
    have b : f.rank ≤ g.rank := by
      rw [eq]
      exact le_of_not_gt (wellFounded_lt.not_lt_min S (show g.rank ∈ S from ⟨m,g,ng,rfl⟩))
    exact hf (smaller hg b)
  · refine ⟨0,fun m hm => le_antisymm (hc hm) ?_⟩
    intro f _
    exact of_not_not fun h => ne ⟨_,m,f,h,rfl⟩

def below (K V : Type) [Field K] [AddCommGroup V] [Module K V] (n : ℕ) :
    TwoSidedIdeal (End K V) :=
  TwoSidedIdeal.mk' {f | f.rank < ℵ_ (n:Ordinal)}
    (by change LinearMap.rank (0 : End K V) < _; rw [LinearMap.rank_zero]; exact aleph_pos _)
    (fun {x y} hx hy => (x.rank_add_le y).trans_lt (add_lt_of_lt (aleph0_le_aleph _) hx hy))
    (fun {x} hx => by
      rw [show -x = (-1 : End K V) * x by simp]
      exact (LinearMap.rank_comp_le_right x (-1 : End K V)).trans_lt hx)
    (fun {x y} hy => (LinearMap.rank_comp_le_right y x).trans_lt hy)
    (fun {x y} hx => (LinearMap.rank_comp_le_left y x).trans_lt hx)

theorem mem (n : ℕ) (f : End K V) : f ∈ below K V n ↔ f.rank < ℵ_ (n:Ordinal) :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

theorem realise (h : Module.rank K V = ℵ_ ω) (n : ℕ) :
    ∃ f : End K V, f.rank = ℵ_ (n:Ordinal) := by
  let W := (ℵ_ (n:Ordinal)).ord.ToType →₀ K
  have hw : Module.rank K W = ℵ_ (n:Ordinal) := by
    unfold W
    rw [rank_finsupp_self',mk_toType,card_ord]
  obtain ⟨i,hi⟩ := rank_le_iff_exists_linearMap.mp
    (show Module.rank K W ≤ Module.rank K V by
      rw [hw,h]; exact (aleph_lt_aleph.mpr (natCast_lt_omega0 n)).le)
  obtain ⟨r,hr⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have onto : r.range = ⊤ := LinearMap.range_eq_top.mpr fun w => ⟨i w,LinearMap.congr_fun hr w⟩
  refine ⟨i.comp r,?_⟩
  rw [LinearMap.rank,LinearMap.range_comp_of_range_eq_top i onto]
  exact (LinearEquiv.ofInjective i hi).rank_eq.symm.trans hw

theorem counter (h : Module.rank K V = ℵ_ ω) :
    DCC (End K V) ∧ StrictMono (below K V) ∧ ¬ ACC (End K V) := by
  have strict : StrictMono (below K V) := by
    intro m n mn
    have a : ℵ_ (m:Ordinal) < ℵ_ (n:Ordinal) := aleph_lt_aleph.mpr (by exact_mod_cast mn)
    refine lt_of_le_not_ge (fun f hf => (mem n f).mpr (((mem m f).mp hf).trans a)) ?_
    obtain ⟨f,e⟩ := realise h m
    intro ge
    exact (lt_irrefl _) (e ▸ (mem m f).mp (ge ((mem n f).mpr (e ▸ a))))
  refine ⟨descending,strict,fun acc => ?_⟩
  obtain ⟨n,hn⟩ := acc _ strict.monotone
  exact (strict n.lt_succ_self).ne' (hn (n+1) n.le_succ)

theorem coordinates (B : Type) (size : #B = ℵ_ ω) :
    Module.rank ℚ (B →₀ ℚ) = ℵ_ ω ∧ DCC (End ℚ (B →₀ ℚ)) ∧
    StrictMono (below ℚ (B →₀ ℚ)) ∧ ¬ ACC (End ℚ (B →₀ ℚ)) := by
  have h : Module.rank ℚ (B →₀ ℚ) = ℵ_ ω := by rw [rank_finsupp_self',size]
  exact ⟨h,counter h⟩

abbrev ExampleSpace : Type := (ℵ_ ω).ord.ToType →₀ ℚ

theorem exampleRing :
    Module.rank ℚ ExampleSpace = ℵ_ ω ∧
    DCC (End ℚ ExampleSpace) ∧ ¬ ACC (End ℚ ExampleSpace) := by
  have h : Module.rank ℚ ExampleSpace = ℵ_ ω := by
    unfold ExampleSpace
    rw [rank_finsupp_self',mk_toType,card_ord]
  exact ⟨h,(counter h).1,(counter h).2.2⟩

end Arche.RankIdeals
