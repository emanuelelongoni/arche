import Mathlib
import Arche.Lessons.RiemannIntegral.Defs

noncomputable section
namespace Arche.Lessons.RiemannIntegral.Rules
open Set Defs
variable {a b d : ℝ} {f g : ℝ → ℝ}

lemma tight (h : Integrable f a b) (k : Integrable g a b) {ε : ℝ} (e : 0 < ε) :
    ∃ p : Defs.Partition a b, upper f p - lower f p + (upper g p - lower g p) < ε := by
  obtain ⟨p,P⟩ := h.2 _ (half_pos e)
  obtain ⟨q,Q⟩ := k.2 _ (half_pos e)
  obtain ⟨r,A,B⟩ := common p q
  obtain ⟨C,D⟩ := A f h.1
  obtain ⟨E,F⟩ := B g k.1
  exact ⟨r,by linarith⟩

lemma squeeze (h : Bounded f a b) (c : ℝ)
    (H : ∀ ε : ℝ, 0 < ε → ∃ p : Defs.Partition a b, ∃ l u : ℝ,
      l ≤ lower f p ∧ upper f p ≤ u ∧ l ≤ c ∧ c ≤ u ∧ u-l < ε) :
    Integrable f a b ∧ integral f a b = c := by
  constructor
  · refine ⟨h,fun ε e => ?_⟩
    obtain ⟨p,l,u,A,B,_,_,C⟩ := H ε e
    exact ⟨p,by linarith⟩
  · by_contra ne
    obtain ⟨p,l,u,A,B,C,D,E⟩ := H _ (abs_pos.mpr (sub_ne_zero.mpr ne))
    obtain ⟨F,G⟩ := enclosure h p
    exact (not_le.mpr E) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- ana.integral.rules.proof (a), addition by simultaneous refinement. -/
theorem add (h : Integrable f a b) (k : Integrable g a b) :
    Integrable (f+g) a b ∧ integral (f+g) a b = integral f a b + integral g a b := by
  have sums (p : Defs.Partition a b) (hf : Bounded f a b) (hg : Bounded g a b) :
      lower f p + lower g p ≤ lower (f+g) p ∧ upper (f+g) p ≤ upper f p + upper g p := by
    clear h k
    induction p with
    | @one x y e =>
      have A := le_lo (f := f+g) e.le (fun _ ht => add_le_add (hf.bounds ht).1 (hg.bounds ht).1)
      have B := hi_le (f := f+g) e.le (fun _ ht => add_le_add (hf.bounds ht).2 (hg.bounds ht).2)
      simpa only [lower,upper,Defs.Partition.total,add_mul] using
        And.intro (mul_le_mul_of_nonneg_right A (sub_nonneg.mpr e.le))
          (mul_le_mul_of_nonneg_right B (sub_nonneg.mpr e.le))
    | join p q L R =>
      obtain ⟨A,B⟩ := L (hf.sub le_rfl q.lt.le) (hg.sub le_rfl q.lt.le)
      obtain ⟨C,D⟩ := R (hf.sub p.lt.le le_rfl) (hg.sub p.lt.le le_rfl)
      change lower f p + lower f q + (lower g p + lower g q) ≤ lower (f+g) p + lower (f+g) q ∧
        upper (f+g) p + upper (f+g) q ≤ upper f p + upper f q + (upper g p + upper g q)
      constructor <;> linarith
  obtain ⟨M,H⟩ := h.1
  obtain ⟨N,K⟩ := k.1
  apply squeeze ⟨M+N,fun t ht => (abs_add_le _ _).trans (add_le_add (H t ht) (K t ht))⟩
  intro ε e
  obtain ⟨p,P⟩ := tight h k e
  obtain ⟨A,B⟩ := sums p h.1 k.1
  obtain ⟨C,D⟩ := enclosure h.1 p
  obtain ⟨E,F⟩ := enclosure k.1 p
  exact ⟨p,_,_,A,B,add_le_add C E,add_le_add D F,by linarith⟩

/-- ana.integral.rules.proof (a), negative factors reverse the bounds. -/
theorem scale (h : Integrable f a b) (c : ℝ) :
    Integrable (fun t => c*f t) a b ∧ integral (fun t => c*f t) a b = c*integral f a b := by
  let g := fun t => c*f t
  obtain ⟨M,H⟩ := h.1
  apply squeeze ⟨|c| *M,fun t ht => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (H t ht) (abs_nonneg _)⟩
  intro ε e
  obtain ⟨p,P⟩ := h.2 _ (div_pos e (show 0 < |c|+1 by positivity))
  have gap := sub_nonneg.mpr (cellBounds h.1 p).2.1
  have E := (lt_div_iff₀ (show 0 < |c|+1 by positivity)).mp P
  obtain ⟨A,B⟩ := enclosure h.1 p
  rcases le_total 0 c with C|C
  · have aux {x y : ℝ} (q : Defs.Partition x y) (k : Bounded f x y) :
        c*lower f q ≤ lower g q ∧ upper g q ≤ c*upper f q := by
      induction q with
      | one r =>
        have L := le_lo (f := g) r.le (fun _ ht => mul_le_mul_of_nonneg_left (k.bounds ht).1 C)
        have U := hi_le (f := g) r.le (fun _ ht => mul_le_mul_of_nonneg_left (k.bounds ht).2 C)
        simpa only [lower,upper,Defs.Partition.total,mul_assoc] using
          And.intro (mul_le_mul_of_nonneg_right L (sub_nonneg.mpr r.le))
            (mul_le_mul_of_nonneg_right U (sub_nonneg.mpr r.le))
      | join u v l r =>
        obtain ⟨I,J⟩ := l (k.sub le_rfl v.lt.le)
        obtain ⟨K,L⟩ := r (k.sub u.lt.le le_rfl)
        change c*(lower f u + lower f v) ≤ lower g u + lower g v ∧
          upper g u + upper g v ≤ c*(upper f u + upper f v)
        rw [mul_add,mul_add]; exact ⟨add_le_add I K,add_le_add J L⟩
    rw [abs_of_nonneg C] at E
    exact ⟨p,_,_,(aux p h.1).1,(aux p h.1).2,mul_le_mul_of_nonneg_left A C,
      mul_le_mul_of_nonneg_left B C,by linarith⟩

  · have aux {x y : ℝ} (q : Defs.Partition x y) (k : Bounded f x y) :
        c*upper f q ≤ lower g q ∧ upper g q ≤ c*lower f q := by
      induction q with
      | one r =>
        have L := le_lo (f := g) r.le (fun _ ht => mul_le_mul_of_nonpos_left (k.bounds ht).2 C)
        have U := hi_le (f := g) r.le (fun _ ht => mul_le_mul_of_nonpos_left (k.bounds ht).1 C)
        simpa only [lower,upper,Defs.Partition.total,mul_assoc] using
          And.intro (mul_le_mul_of_nonneg_right L (sub_nonneg.mpr r.le))
            (mul_le_mul_of_nonneg_right U (sub_nonneg.mpr r.le))
      | join u v l r =>
        obtain ⟨I,J⟩ := l (k.sub le_rfl v.lt.le)
        obtain ⟨K,L⟩ := r (k.sub u.lt.le le_rfl)
        change c*(upper f u + upper f v) ≤ lower g u + lower g v ∧
          upper g u + upper g v ≤ c*(lower f u + lower f v)
        rw [mul_add,mul_add]; exact ⟨add_le_add I K,add_le_add J L⟩
    rw [abs_of_nonpos C] at E
    exact ⟨p,_,_,(aux p h.1).1,(aux p h.1).2,mul_le_mul_of_nonpos_left B C,
      mul_le_mul_of_nonpos_left A C,by linarith⟩


/-- ana.integral.rules.proof (b), comparison of lower sums. -/
theorem mono (h : Integrable f a b) (k : Integrable g a b)
    (H : ∀ t ∈ Icc a b, f t ≤ g t) : integral f a b ≤ integral g a b := by
  obtain ⟨p,hp⟩ := h.2 1 one_pos
  rw [integral,ite_eq_left p.lt]
  apply csSup_le ⟨_,mem_range_self p⟩
  rintro _ ⟨q,rfl⟩
  apply le_trans _ (enclosure k.1 q).1
  have hf := h.1
  clear h k hp p
  induction q with
  | one e =>
    exact mul_le_mul_of_nonneg_right
      (le_lo e.le (fun t ht => (hf.bounds ht).1.trans (H t ht))) (sub_nonneg.mpr e.le)
  | join p q L R =>
    exact add_le_add (L (fun t ht => H t (Icc_subset_Icc le_rfl q.lt.le ht))
      (hf.sub le_rfl q.lt.le)) (R (fun t ht => H t (Icc_subset_Icc p.lt.le le_rfl ht))
      (hf.sub p.lt.le le_rfl))

lemma oscillation {c : ℝ} (e : a < b)
    (H : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x - f y ≤ c) :
    hi f a b - lo f a b ≤ c := by
  apply sub_le_iff_le_add.mpr
  apply hi_le e.le
  intro x hx
  rw [add_comm, ← sub_le_iff_le_add]
  exact le_lo e.le (fun y hy => by linarith [H x hx y hy])

/-- ana.integral.rules.proof (b), contraction of oscillation and two comparisons. -/
theorem absolute (h : Integrable f a b) :
    Integrable (fun x => |f x|) a b ∧ |integral f a b| ≤ integral (fun x => |f x|) a b := by
  let g := fun x => |f x|
  have k : Integrable g a b := by
    obtain ⟨M,H⟩ := h.1
    refine ⟨⟨M,fun t ht => by simpa [g] using H t ht⟩,fun ε e => ?_⟩
    obtain ⟨p,P⟩ := h.2 ε e
    refine ⟨p,lt_of_le_of_lt ?_ P⟩
    have hf := h.1
    clear h H P
    induction p with
    | @one x y r =>
      have A : hi g x y - lo g x y ≤ hi f x y - lo f x y := by
        apply oscillation r
        intro u hu v hv
        apply (abs_sub_abs_le_abs_sub (f u) (f v)).trans
        obtain ⟨B,C⟩ := hf.bounds hu
        obtain ⟨D,E⟩ := hf.bounds hv
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      simpa only [upper,lower,Defs.Partition.total,sub_mul] using
        mul_le_mul_of_nonneg_right A (sub_nonneg.mpr r.le)
    | join p q L R =>
      change upper g p + upper g q - (lower g p + lower g q) ≤
        upper f p + upper f q - (lower f p + lower f q)
      linarith [L (hf.sub le_rfl q.lt.le),R (hf.sub p.lt.le le_rfl)]
  obtain ⟨N,E⟩ := scale k (-1)
  have A := mono N h (fun t _ => by simpa [g] using neg_abs_le (f t))
  rw [E,neg_one_mul] at A
  exact ⟨k,abs_le.mpr ⟨A,mono h k (fun t _ => le_abs_self _)⟩⟩

/-- ana.integral.rules.proof (c), cutting at d and concatenating. -/
theorem splitAtPoint (l : a < d) (r : d < b) (h : Bounded f a b) :
    (Integrable f a b ↔ Integrable f a d ∧ Integrable f d b) ∧
    (Integrable f a b → integral f a b = integral f a d + integral f d b) := by
  have L := h.sub le_rfl r.le
  have R := h.sub l.le le_rfl
  have forward (k : Integrable f a b) : Integrable f a d ∧ Integrable f d b := by
    have both (ε : ℝ) (e : 0 < ε) : (∃ p : Defs.Partition a d, upper f p - lower f p < ε) ∧
        ∃ q : Defs.Partition d b, upper f q - lower f q < ε := by
      obtain ⟨s,S⟩ := k.2 ε e
      obtain ⟨p,q,H⟩ := cut s l r
      obtain ⟨A,B⟩ := H f h
      change lower f s ≤ lower f p + lower f q at A
      change upper f p + upper f q ≤ upper f s at B
      exact ⟨⟨p,by linarith [(cellBounds R q).2.1]⟩,⟨q,by linarith [(cellBounds L p).2.1]⟩⟩
    exact ⟨⟨L,fun ε e => (both ε e).1⟩,⟨R,fun ε e => (both ε e).2⟩⟩
  have back (k : Integrable f a d ∧ Integrable f d b) :
      Integrable f a b ∧ integral f a b = integral f a d + integral f d b := by
    apply squeeze h
    intro ε e
    obtain ⟨p,P⟩ := k.1.2 _ (half_pos e)
    obtain ⟨q,Q⟩ := k.2.2 _ (half_pos e)
    obtain ⟨A,B⟩ := enclosure L p
    obtain ⟨C,D⟩ := enclosure R q
    exact ⟨p.join q,lower f p + lower f q,upper f p + upper f q,le_rfl,le_rfl,
      add_le_add A C,add_le_add B D,by linarith⟩
  exact ⟨⟨forward,fun k => (back k).1⟩,fun k => (back (forward k)).2⟩


/-- ana.integral.rules.proof, all three parts with independent splitting hypothesis. -/
theorem rules (h : Integrable f a b) (k : Integrable g a b) (c : ℝ) :
    (Integrable (f+g) a b ∧ integral (f+g) a b = integral f a b + integral g a b) ∧
    (Integrable (fun t => c*f t) a b ∧ integral (fun t => c*f t) a b = c*integral f a b) ∧
    ((∀ t ∈ Icc a b, f t ≤ g t) → integral f a b ≤ integral g a b) ∧
    (Integrable (fun t => |f t|) a b ∧ |integral f a b| ≤ integral (fun t => |f t|) a b) ∧
    ∀ (u : ℝ → ℝ) (x y z : ℝ), x < y → y < z → Bounded u x z →
      (Integrable u x z ↔ Integrable u x y ∧ Integrable u y z) ∧
      (Integrable u x z → integral u x z = integral u x y + integral u y z) :=
  ⟨add h k,scale h c,mono h k,absolute h,fun _ _ _ _ => splitAtPoint⟩

end Arche.Lessons.RiemannIntegral.Rules
