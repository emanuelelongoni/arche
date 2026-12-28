import Mathlib
import Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy

namespace Arche.Lessons.Astra.SeriesFittingLemma1.Sums

open Arche.Lessons.GroupSeries.Defs Arche.Lessons.GroupSeries.NormalEndomorphismDichotomy

variable {G : Type*} [Group G] {f g s : G →* G}

/-- The graph of the partial sum operation. -/
def Adds (f g s : G →* G) : Prop := ∀ x, s x = f x * g x

theorem criterion (f g : G →* G) :
    (∃ s, Adds f g s) ↔ ∀ x y, f x * g y = g y * f x := by
  constructor
  · rintro ⟨s, h⟩ x y
    have e := s.map_mul y x
    rw [h, h, h, map_mul, map_mul] at e
    simp only [mul_assoc, mul_right_inj] at e
    simpa only [← mul_assoc, mul_left_inj] using e
  · intro h
    refine ⟨{ toFun := fun x => f x * g x
              map_one' := by simp
              map_mul' := ?_ }, fun _ => rfl⟩
    intro x y
    simp only [map_mul]
    rw [mul_assoc, ← mul_assoc (f y), h y x]
    simp only [mul_assoc]

theorem normal_sum (hf : NormalEnd f) (hg : NormalEnd g) (e : Adds f g s) : NormalEnd s := by
  intro a x
  rw [e, hf, hg, e]
  group

theorem expand (f g : G →* G) :
    ((∃ s, Adds f g s) ↔ ∀ x ∈ f.range, ∀ y ∈ g.range, x*y = y*x) ∧
    (∀ s, Adds f g s →
      Adds g f s ∧ (∀ t, Adds g f t → t = s) ∧
      (NormalEnd f → NormalEnd g → NormalEnd s) ∧
      ∀ h : G →* G, Adds (h.comp f) (h.comp g) (h.comp s) ∧
        Adds (f.comp h) (g.comp h) (s.comp h)) ∧
    Adds f 1 f ∧ ((∃ s, Adds f f s) ↔ IsMulCommutative f.range) ∧
    ((∃ s, Adds (MonoidHom.id G) (MonoidHom.id G) s) ↔ IsMulCommutative G) ∧
    (IsMulCommutative G → ∃ s, Adds f g s) := by
  refine ⟨(criterion f g).trans ?_, ?_, fun x => (mul_one _).symm,
    (criterion f f).trans ?_, (criterion _ _).trans ?_, ?_⟩
  · constructor
    · rintro h _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact h x y
    · exact fun h x y => h _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  · intro s hs
    have comm := (criterion _ _).mp ⟨s,hs⟩
    have swap : Adds g f s := fun x => (hs x).trans (comm x x)
    refine ⟨swap, fun t ht => MonoidHom.ext fun x => (ht x).trans (swap x).symm,
      fun hf hg => normal_sum hf hg hs, fun h => ⟨?_, fun x => hs (h x)⟩⟩
    intro x
    exact (congrArg h (hs x)).trans (map_mul h _ _)
  · constructor
    · intro h
      refine ⟨⟨?_⟩⟩
      rintro ⟨_,x,rfl⟩ ⟨_,y,rfl⟩
      exact Subtype.ext (h x y)
    · intro h x y
      exact congrArg Subtype.val (h.is_comm.comm (⟨_,x,rfl⟩ : f.range) ⟨_,y,rfl⟩)
  · exact ⟨fun h => ⟨⟨h⟩⟩, fun h => h.is_comm.comm⟩
  · exact fun h => (criterion _ _).mpr fun x y => h.is_comm.comm _ _

/-- For abelian groups the usual additive endomorphism ring realizes both operations. -/
theorem abelian_ring (M : Type*) [AddCommGroup M] :
    Nonempty (Ring (AddMonoid.End M)) ∧
    ∀ f g : AddMonoid.End M, ∀ x, (f+g) x = f x + g x ∧ (f*g) x = f (g x) :=
  ⟨⟨inferInstance⟩, fun _ _ _ => ⟨rfl,rfl⟩⟩

/-- A nilpotent first summand of the identity forces the other to have trivial kernel. -/
theorem fixed {a b : G →* G} (e : Adds a b (MonoidHom.id G))
    (ha : NilpotentEnd a) : Function.Injective b := by
  obtain ⟨r, _, hr⟩ := ha
  refine (injective_iff_map_eq_one b).mpr ?_
  intro x hx
  have h : x = a x * b x := e x
  rw [hx, mul_one] at h
  exact (Function.iterate_fixed h.symm r).symm.trans (hr x)

section
variable (hG : Indecomposable G) (hi : MaxOn G fun H => H.Normal)
    (hd : MinOn G fun H => H.Normal)
include hG hi hd

/-- Divide a noninjective normal endomorphism on the right by a normal
automorphism. The result is nilpotent by the dichotomy. -/
theorem divide {u : G →* G} (hu : NormalEnd u) (hn : NilpotentEnd u)
    (hs : NormalEnd s) (hb : Function.Bijective s) :
    NilpotentEnd (u.comp (MulEquiv.ofBijective s hb).symm.toMonoidHom) := by
  have := hG.1
  let e := MulEquiv.ofBijective s hb
  have ne : NormalEnd e.symm.toMonoidHom := by
    intro g y
    apply e.symm_apply_eq.mpr
    change g*y*g⁻¹ = s (g * e.symm y * g⁻¹)
    rw [hs, show s (e.symm y) = y from e.apply_symm_apply y]
  have norm : NormalEnd (u.comp e.symm.toMonoidHom) := by
    intro g y
    rw [MonoidHom.comp_apply, ne, hu, MonoidHom.comp_apply]
  apply (dichotomy hG hi hd _ norm).2.1
  intro inj
  apply not_injective_of_nilpotent hn
  intro x y h
  apply e.injective
  exact inj (by change u (e.symm (e x)) = u (e.symm (e y)); simpa using h)

/-- Shared reduction of the two nilpotent-sum proofs. -/
theorem reduce (hf : NormalEnd f) (hg : NormalEnd g) (e : Adds f g s)
    (nf : NilpotentEnd f) (ng : NilpotentEnd g) (hs : Function.Bijective s) :
    ∃ a b : G →* G, Adds a b (MonoidHom.id G) ∧ NilpotentEnd a ∧ NilpotentEnd b := by
  let k := MulEquiv.ofBijective s hs
  have ns := normal_sum hf hg e
  exact ⟨f.comp k.symm.toMonoidHom, g.comp k.symm.toMonoidHom,
    fun x => (k.apply_symm_apply x).symm.trans (e (k.symm x)),
    divide hG hi hd hf nf ns hs, divide hG hi hd hg ng ns hs⟩

theorem kernel (hf : NormalEnd f) (hg : NormalEnd g) (e : Adds f g s) :
    (NilpotentEnd f → NilpotentEnd g → NilpotentEnd s) ∧
    (Function.Bijective s → Function.Bijective f ∨ Function.Bijective g) := by
  have := hG.1
  have bad (nf : NilpotentEnd f) (ng : NilpotentEnd g) (hs : Function.Bijective s) : False := by
    obtain ⟨a,b,ab,ha,hb⟩ := reduce hG hi hd hf hg e nf ng hs
    exact not_injective_of_nilpotent hb (fixed ab ha)
  refine ⟨fun nf ng => (dichotomy hG hi hd _ (normal_sum hf hg e)).1.or.resolve_right
    (bad nf ng), fun hb => ?_⟩
  by_contra! h
  exact bad ((dichotomy hG hi hd _ hf).1.or.resolve_right h.1)
    ((dichotomy hG hi hd _ hg).1.or.resolve_right h.2) hb

theorem nil_and_auto (hf : NormalEnd f) (hg : NormalEnd g) (e : Adds f g s)
    (nf : NilpotentEnd f) (bg : Function.Bijective g) : Function.Bijective s := by
  have := hG.1
  let k := MulEquiv.ofBijective g bg
  let a := f.comp k.symm.toMonoidHom
  obtain ⟨r, _, hr⟩ := divide hG hi hd hf nf hg bg
  have inj : Function.Injective s := by
    refine (injective_iff_map_eq_one s).mpr ?_
    intro x hx
    rw [e] at hx
    have h1 : a (k x) = (k x)⁻¹ := by
      change f (k.symm (k x)) = _
      rw [k.symm_apply_apply]
      exact mul_eq_one_iff_eq_inv.mp hx
    have h2 : (a : G → G)^[2] (k x) = k x := by
      change a (a (k x)) = _
      rw [h1, map_inv, h1, inv_inv]
    have hh := Function.iterate_fixed h2 r
    rw [← Function.iterate_mul, two_mul, Function.iterate_add_apply] at hh
    have he : (a : G → G)^[r] (k x) = 1 := hr _
    rw [he, ← iter_apply, map_one] at hh
    exact k.injective (hh.symm.trans (map_one k).symm)
  exact (dichotomy hG hi hd _ (normal_sum hf hg e)).1.or.resolve_left
    (fun h => not_injective_of_nilpotent h inj)

end

theorem example_two :
    Adds (MonoidHom.id (Multiplicative (ZMod 2))) (MonoidHom.id _) 1 ∧
    NilpotentEnd (1 : Multiplicative (ZMod 2) →* Multiplicative (ZMod 2)) :=
  ⟨by intro x; exact (by decide : ∀ x : Multiplicative (ZMod 2), 1 = x*x) x,
    ⟨1,le_rfl,fun _ => rfl⟩⟩

end Arche.Lessons.Astra.SeriesFittingLemma1.Sums
