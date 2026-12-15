import Arche.Lessons.Products.OneProbe

/-! A third source for the product experiment. The horizontal axis is a retract. -/
namespace Arche.OneProbe

variable {P G H : Type*} [Group P] [Group G] [Group H]
  (p : P →* G) (q : P →* H)

/-- Extend requests along the projection, restrict the lift, then extend a rival. -/
theorem firstAxis (test : Test (Integers × Integers) p q) : Test Integers p q := by
  let π := MonoidHom.fst Integers Integers
  let i := MonoidHom.inl Integers Integers
  have back (n : Integers) : π (i n) = n := rfl
  intro a b
  obtain ⟨u, ⟨l, r⟩, only⟩ := test (a.comp π) (b.comp π)
  refine ⟨u.comp i, ⟨?_, ?_⟩, ?_⟩
  · exact MonoidHom.ext fun n => (DFunLike.congr_fun l (i n)).trans (congrArg a (back n))
  · exact MonoidHom.ext fun n => (DFunLike.congr_fun r (i n)).trans (congrArg b (back n))
  rintro v ⟨vl, vr⟩
  have rival : v.comp π = u := only (v.comp π)
    ⟨MonoidHom.ext fun z => DFunLike.congr_fun vl (π z),
     MonoidHom.ext fun z => DFunLike.congr_fun vr (π z)⟩
  exact MonoidHom.ext fun n => (congrArg v (back n)).symm.trans (DFunLike.congr_fun rival (i n))

/-- The product property specialises to the lattice. Recover it by the integer test. -/
theorem latticeIff : (∀ (S : Type) [Group S], Test S p q) ↔ Test (Integers × Integers) p q :=
  ⟨fun all => all (Integers × Integers), fun test => allSources p q (firstAxis p q test)⟩

end Arche.OneProbe
