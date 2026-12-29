import Mathlib

namespace Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Grid
noncomputable section

abbrev Pt := ℤ × ℤ
variable (I B : Finset Pt)

def ClosedGrid : Prop :=
  ∀ x ∈ I, (x.1+1,x.2) ∈ I ∪ B ∧ (x.1-1,x.2) ∈ I ∪ B ∧
    (x.1,x.2+1) ∈ I ∪ B ∧ (x.1,x.2-1) ∈ I ∪ B

abbrev S := ↥(I ∪ B : Finset Pt)

variable {I B} (H : ClosedGrid I B)

def avg (f : S I B → ℝ) (x : S I B) (h : x.val ∈ I) :=
  (f ⟨(x.val.1+1,x.val.2),(H _ h).1⟩ + f ⟨(x.val.1-1,x.val.2),(H _ h).2.1⟩ +
   f ⟨(x.val.1,x.val.2+1),(H _ h).2.2.1⟩ + f ⟨(x.val.1,x.val.2-1),(H _ h).2.2.2⟩) / 4

private def system : (S I B → ℝ) →ₗ[ℝ] (S I B → ℝ) where
  toFun f x := if h : x.val ∈ I then f x - avg H f x h else f x
  map_add' f g := by
    funext x
    simp only [Pi.add_apply]
    split <;> simp [avg]
    ring
  map_smul' c f := by
    funext x
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split <;> simp [avg]
    ring

private lemma nonpos (f : S I B → ℝ) (hf : system H f = 0) (x : S I B) : f x ≤ 0 := by
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_max_image f ⟨x, Finset.mem_univ _⟩
  let T := Finset.univ.filter (fun y => f y = f m)
  obtain ⟨z,hz,hz'⟩ := T.exists_max_image (fun y => y.val.1)
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have he := (Finset.mem_filter.mp hz).2
  have hmax (y : S I B) : f y ≤ f z := (hm y (Finset.mem_univ _)).trans_eq he.symm
  have eq := congrFun hf z
  change (if h : z.val ∈ I then f z - avg H f z h else f z) = 0 at eq
  split at eq
  · rename_i h
    let r : S I B := ⟨(z.val.1+1,z.val.2),(H _ h).1⟩
    have hr : f r = f z := by
      unfold avg at eq
      exact (hmax r).antisymm (by
        unfold r
        linarith [
          hmax ⟨(z.val.1-1,z.val.2),(H _ h).2.1⟩,
          hmax ⟨(z.val.1,z.val.2+1),(H _ h).2.2.1⟩,
          hmax ⟨(z.val.1,z.val.2-1),(H _ h).2.2.2⟩])
    have bad : z.val.1 + 1 ≤ z.val.1 := hz' r
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.trans he⟩)
    omega
  · exact (hmax x).trans_eq eq

theorem certificate (I B : Finset Pt) (hd : Disjoint I B) (H : ClosedGrid I B) (g : B → ℝ) :
    ∃! f : S I B → ℝ,
      (∀ b : B, f ⟨b.val, Finset.mem_union_right _ b.property⟩ = g b) ∧
      ∀ x : S I B, ∀ h : x.val ∈ I, f x = avg H f x h := by
  have inj : Function.Injective (system H) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    funext x
    have h := nonpos H (-f) (by rw [map_neg,hf,neg_zero]) x
    exact (nonpos H f hf x).antisymm (neg_nonpos.mp h)
  let v : S I B → ℝ := fun x => if h : x.val ∈ B then g ⟨x.val,h⟩ else 0
  have bij : Function.Bijective (system H) := ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  obtain ⟨f,hf,hu⟩ := bij.existsUnique v
  refine ⟨f, ⟨?_,?_⟩, ?_⟩
  · intro b
    have hn : b.val ∉ I := fun h => Finset.disjoint_left.mp hd h b.property
    simpa [system,v,hn,b.property] using congrFun hf ⟨b.val,Finset.mem_union_right _ b.property⟩
  · intro x h
    have hn := Finset.disjoint_left.mp hd h
    simpa [system,v,h,hn,sub_eq_zero] using congrFun hf x
  · rintro u ⟨hb,hi⟩
    apply hu
    funext x
    by_cases h : x.val ∈ I
    · simp [system,v,h,Finset.disjoint_left.mp hd h,hi x h]
    · have h' := (Finset.mem_union.mp x.property).resolve_left h
      simpa [system,v,h,h'] using hb ⟨x.val,h'⟩

end
end Arche.Lessons.Astra.ClaimsDevAnaSpreadSettleFourPlates1.Grid
