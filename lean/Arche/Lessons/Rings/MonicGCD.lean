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
  let I := Ideal.span ({f,g} : Set F[X])
  let c := Submodule.IsPrincipal.generator I
  have hc : Ideal.span {c} = I := Ideal.span_singleton_generator I
  have hf : f ∈ I := Ideal.subset_span (by simp)
  have hg : g ∈ I := Ideal.subset_span (by simp)
  have nc : c ≠ 0 := by
    intro z
    rw [z,Ideal.span_singleton_eq_bot.mpr rfl] at hc
    exact h.elim (fun a => a (Ideal.mem_bot.mp (hc.symm ▸ hf)))
      (fun a => a (Ideal.mem_bot.mp (hc.symm ▸ hg)))
  let t := normalize c
  have mt : t.Monic := monic_normalize nc
  have ht : Ideal.span {t} = I :=
    (Ideal.span_singleton_eq_span_singleton.mpr (normalize_associated c)).trans hc
  have ht' : t ∈ I := ht ▸ Ideal.mem_span_singleton_self t
  obtain ⟨a,b,e⟩ := Ideal.mem_span_pair.mp ht'
  have q : Greatest f g t := by
    refine ⟨Ideal.mem_span_singleton.mp (ht.symm ▸ hf),
      Ideal.mem_span_singleton.mp (ht.symm ▸ hg),?_⟩
    intro u uf ug
    rw [← e]
    exact dvd_add (dvd_mul_of_dvd_right uf a) (dvd_mul_of_dvd_right ug b)
  have unique (v : F[X]) (mv : v.Monic) (r : Greatest f g v) : v = t :=
    eq_of_monic_of_associated mv mt
      (associated_of_dvd_dvd (q.2.2 _ r.1 r.2.1) (r.2.2 _ q.1 q.2.1))
  rw [unique (d f g) (monic h) (universal f g)]
  exact ⟨mt,q,unique,ht,a,b,e⟩

/-- Two nonzero remainders, the exact division and the two multipliers over ℚ. -/
theorem successive :
    let f : ℚ[X] := X^4 + X^3 + 2*X^2 + X
    let g : ℚ[X] := X^3 + X^2 + X
    let r : ℚ[X] := X^2 + X
    f = X*g + r ∧ r.degree < g.degree ∧
    g = X*r + X ∧ (X : ℚ[X]).degree < r.degree ∧ r = (X+1)*X ∧
    d f g = X ∧ (-X)*f+(X^2+1)*g = X := by
  intro f g r
  have h₁ : f = X*g + r := by unfold f g r; ring
  have h₂ : g = X*r + X := by unfold g r; ring
  have h₃ : r = (X+1)*X := by unfold r; ring
  have hr : r.natDegree = 2 := by unfold r; compute_degree!
  have hg : g.natDegree = 3 := by unfold g; compute_degree!
  have back : (-X)*f+(X^2+1)*g = X := by
    have e₁ : r = f-X*g := by rw [h₁]; ring
    have e₂ : X = g-X*r := by rw [h₂]; ring
    calc
      _ = g-X*(f-X*g) := by ring
      _ = X := by rw [← e₁,← e₂]
  refine ⟨h₁,degree_lt_degree (by omega),h₂,degree_lt_degree (by rw [natDegree_X]; omega),h₃,?_,back⟩
  have xr : X ∣ r := ⟨X+1,by rw [h₃,mul_comm]⟩
  have xg : X ∣ g := by rw [h₂]; exact dvd_add (dvd_mul_of_dvd_right xr _) dvd_rfl
  have xf : X ∣ f := by rw [h₁]; exact dvd_add (dvd_mul_of_dvd_right xg _) xr
  symm
  apply (canonical f g (Or.inr (by intro h; simp [h] at hg))).2.2.1 _ monic_X
  refine ⟨xf,xg,?_⟩
  intro u uf ug
  exact back ▸ dvd_add (dvd_mul_of_dvd_right uf (-X)) (dvd_mul_of_dvd_right ug (X^2+1))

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
