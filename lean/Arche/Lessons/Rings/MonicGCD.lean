import Mathlib
namespace Arche.MonicGCD
open Polynomial
noncomputable section
open scoped Classical
variable {F E : Type*} [Field F] [Field E]

def d (f g : F[X]) := GCDMonoid.gcd f g
def Greatest (f g t : F[X]) :=
  t ∣ f ∧ t ∣ g ∧ ∀ u, u ∣ f → u ∣ g → u ∣ t

theorem universal (f g : F[X]) : Greatest f g (d f g) :=
  ⟨gcd_dvd_left f g, gcd_dvd_right f g, fun _ => dvd_gcd⟩

theorem span (f g : F[X]) : Ideal.span {d f g} = Ideal.span {f,g} :=
  span_gcd f g

theorem combination (f g : F[X]) : ∃ a b, a*f+b*g = d f g := by
  apply Ideal.mem_span_pair.mp
  rw [← span]
  exact Ideal.subset_span (by simp)

theorem nz {f g : F[X]} (h : f ≠ 0 ∨ g ≠ 0) : d f g ≠ 0 := by
  intro e
  obtain ⟨a,b⟩ := (gcd_eq_zero_iff f g).mp e
  exact h.elim (· a) (· b)

theorem monic {f g : F[X]} (h : f ≠ 0 ∨ g ≠ 0) : (d f g).Monic := by
  have t := monic_normalize (nz h)
  unfold d at *
  rwa [normalize_gcd] at t

theorem canonical (f g : F[X]) (h : f ≠ 0 ∨ g ≠ 0) :
    (d f g).Monic ∧ Greatest f g (d f g) ∧
    (∀ t, t.Monic → Greatest f g t → t = d f g) ∧
    Ideal.span {d f g} = Ideal.span {f,g} ∧ ∃ a b, a*f+b*g = d f g := by
  have q := universal f g
  refine ⟨monic h,q,?_,span f g,combination f g⟩
  intro t ht r
  exact eq_of_monic_of_associated ht (monic h)
    (associated_of_dvd_dvd (q.2.2 _ r.1 r.2.1) (r.2.2 _ q.1 q.2.1))

theorem bothZero (F : Type*) [Field F] :
    d (0:F[X]) 0 = 0 ∧ ¬ ∃ t : F[X], t.Monic ∧ Greatest 0 0 t := by
  refine ⟨(gcd_eq_zero_iff _ _).mpr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨t,mt,gt⟩
  exact mt.ne_zero (zero_dvd_iff.mp (gt.2.2 0 dvd_rfl dvd_rfl))

theorem extend (i : F →+* E) (f g : F[X]) :
    (d f g).map i = d (f.map i) (g.map i) := by
  by_cases z : f = 0 ∧ g = 0
  · obtain ⟨rfl,rfl⟩ := z
    simp [(bothZero F).1,(bothZero E).1]
  have h : f ≠ 0 ∨ g ≠ 0 := not_and_or.mp z
  have h' : f.map i ≠ 0 ∨ g.map i ≠ 0 := h.imp map_ne_zero map_ne_zero
  have u := universal f g
  have v := universal (f.map i) (g.map i)
  apply eq_of_monic_of_associated ((monic h).map i) (monic h')
  refine associated_of_dvd_dvd (v.2.2 _ (map_dvd i u.1) (map_dvd i u.2.1)) ?_
  obtain ⟨a,b,e⟩ := combination f g
  rw [← e,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul]
  exact dvd_add (dvd_mul_of_dvd_right v.1 _) (dvd_mul_of_dvd_right v.2.1 _)

def coeffField (f g : F[X]) :=
  Subfield.closure (Set.range f.coeff ∪ Set.range g.coeff)

theorem smallest (f g : F[X]) :
    (∀ n, f.coeff n ∈ coeffField f g) ∧ (∀ n, g.coeff n ∈ coeffField f g) ∧
    ∀ K : Subfield F, (∀ n, f.coeff n ∈ K) → (∀ n, g.coeff n ∈ K) → coeffField f g ≤ K := by
  refine ⟨fun n => Subfield.subset_closure (Or.inl ⟨n,rfl⟩),
    fun n => Subfield.subset_closure (Or.inr ⟨n,rfl⟩),?_⟩
  intro K a b
  apply Subfield.closure_le.mpr
  rintro _ (⟨n,rfl⟩|⟨n,rfl⟩)
  · exact a n
  · exact b n

theorem liftTo (K : Subfield F) (f : F[X]) (h : ∀ n, f.coeff n ∈ K) :
    ∃ r : K[X], r.map K.subtype = f := by
  apply (mem_lifts _).mp
  exact (lifts_iff_coeff_lifts _).mpr fun n => ⟨⟨_,h n⟩,rfl⟩

theorem descend (f g : F[X]) :
    let K := coeffField f g
    ∃ r s a b : K[X], r.map K.subtype = f ∧ s.map K.subtype = g ∧
      (d r s).map K.subtype = d f g ∧ a*r+b*s = d r s ∧
      a.map K.subtype*f + b.map K.subtype*g = d f g := by
  let K := coeffField f g
  obtain ⟨r,er⟩ := liftTo K f (smallest f g).1
  obtain ⟨s,es⟩ := liftTo K g (smallest f g).2.1
  have eq := extend K.subtype r s
  rw [er,es] at eq
  obtain ⟨a,b,t⟩ := combination r s
  refine ⟨r,s,a,b,er,es,eq,t,?_⟩
  rw [← eq,← t,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,er,es]

end
end Arche.MonicGCD
