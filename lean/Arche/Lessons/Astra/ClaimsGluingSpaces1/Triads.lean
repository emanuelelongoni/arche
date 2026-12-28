import Arche.Lessons.Astra.ClaimsGluingSpaces1.Notes

noncomputable section

namespace Arche.Lessons.Astra.ClaimsGluingSpaces1.Triads

open Notes Set

abbrev Triple := C × C × C

def rearrange (p q : Triple) :=
  p = q ∨ p = (q.1,q.2.2,q.2.1) ∨ p = (q.2.1,q.1,q.2.2) ∨
  p = (q.2.1,q.2.2,q.1) ∨ p = (q.2.2,q.1,q.2.1) ∨ p = (q.2.2,q.2.1,q.1)

abbrev unordered : Setoid Triple where
  r := rearrange
  iseqv := by
    constructor
    · exact fun _ => Or.inl rfl
    · rintro ⟨a,b,c⟩ ⟨d,f,g⟩
      simp only [rearrange,Prod.mk.injEq]
      grind
    · rintro ⟨a,b,c⟩ ⟨d,f,g⟩ ⟨h,i,j⟩
      simp only [rearrange,Prod.mk.injEq]
      grind

abbrev T := ↥{p : ℝ × ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ 0 ≤ p.2.2 ∧ p.1+p.2.1+p.2.2 = 1}
abbrev Prism := Icc (0:ℝ) (1/3) × T

instance : CompactSpace T := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_Icc (a := ((0:ℝ), (0:ℝ), (0:ℝ))) (b := (1,1,1))).of_isClosed_subset
    ((isClosed_le continuous_const (show Continuous (fun p : ℝ × ℝ × ℝ => p.1) by fun_prop)).inter
      ((isClosed_le continuous_const (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.1) by fun_prop)).inter
      ((isClosed_le continuous_const (show Continuous (fun p : ℝ × ℝ × ℝ => p.2.2) by fun_prop)).inter
      (isClosed_eq (show Continuous (fun p : ℝ × ℝ × ℝ => p.1+p.2.1+p.2.2) by fun_prop) continuous_const)))) ?_
  rintro ⟨a,b,c⟩ ⟨ha,hb,hc,h⟩
  exact ⟨⟨ha,hb,hc⟩,by exact ⟨by dsimp; linarith,by exact ⟨by dsimp; linarith,by dsimp; linarith⟩⟩⟩

def seam (p q : Prism) : Prop :=
  (p.1:ℝ) = 0 ∧ (q.1:ℝ) = 1/3 ∧ q.2.val = (p.2.val.2.1,p.2.val.2.2,p.2.val.1)

abbrev twist := Relation.EqvGen.setoid seam

def triad (m a b : ℝ) : Triple :=
  (e (m-(2*a+b)/3),e (m+(a-b)/3),e (m+(a+2*b)/3))

def notes (p : Prism) := triad p.1 p.2.val.1 p.2.val.2.1

abbrev tag := Quotient.mk unordered

lemma turn {m u a b c : ℝ} (hu : u = m+1/3) (hs : a+b+c=1) :
    tag (triad m a b) = tag (triad u b c) := by
  apply Quotient.sound
  apply Or.inr; apply Or.inr; apply Or.inr; apply Or.inr; left
  dsimp [triad]
  rw [show u + (b + 2*c)/3 = m - (2*a+b)/3 + 1 by linarith,period,
      show u - (2*b+c)/3 = m+(a-b)/3 by linarith,
      show u + (b-c)/3 = m+(a+2*b)/3 by linarith]

set_option maxHeartbeats 1000000 in
lemma matched {m u a b c d f g : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 1/3) (hu : 0 ≤ u) (hu' : u ≤ 1/3)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c = 1)
    (hd : 0 ≤ d) (hf : 0 ≤ f) (hg : 0 ≤ g) (ht : d+f+g = 1)
    (he : tag (triad m a b) = tag (triad u d f)) :
    (m=u ∧ a=d ∧ b=f ∧ c=g) ∨ (m=0 ∧ u=1/3 ∧ d=b ∧ f=c ∧ g=a) ∨
      (u=0 ∧ m=1/3 ∧ a=f ∧ b=g ∧ c=d) := by
  have h : rearrange (triad m a b) (triad u d f) := Quotient.exact he
  simp only [rearrange,triad,Prod.mk.injEq] at h
  rcases h with (⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩) <;>
    have h1 := drift i (by linarith) (by linarith) <;>
    have h2 := drift j (by linarith) (by linarith) <;>
    have h3 := drift k (by linarith) (by linarith) <;>
    rcases lt_trichotomy m u with l|l|l
  all_goals
    first
    | have : m < u := by assumption
      right; left; grind
    | have : m = u := by assumption
      left; grind
    | right; right; grind

lemma fibres (p q : Prism) : twist p q ↔ tag (notes p) = tag (notes q) := by
  constructor
  · intro h
    induction h with
    | rel p q h =>
      obtain ⟨h1,h2,h3⟩ := h
      unfold notes
      rw [h3]
      exact turn (by linarith) p.2.property.2.2.2
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · rcases p with ⟨⟨m,hm,hm'⟩,⟨⟨a,b,c⟩,ha,hb,hc,hs⟩⟩
    rcases q with ⟨⟨u,hu,hu'⟩,⟨⟨d,f,g⟩,hd,hf,hg,ht⟩⟩
    intro h
    rcases matched hm hm' hu hu' ha hb hc hs hd hf hg ht h with
        ⟨rfl,rfl,rfl,rfl⟩|⟨i,j,rfl,rfl,rfl⟩|⟨i,j,rfl,rfl,rfl⟩
    · exact twist.refl _
    · exact .rel _ _ ⟨i,j,rfl⟩
    · exact twist.symm (.rel _ _ ⟨i,j,rfl⟩)

lemma sorted {x y z : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (h' : y ≤ z) (hz : z ≤ 1) :
    ∃ p : Prism, tag (notes p) = tag (e x,e y,e z) := by
  let m := (x+y+z)/3
  let a := y-x
  let b := z-y
  let c := x+1-z
  have hs : a+b+c=1 := by unfold a b c; ring
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hc : 0 ≤ c := by unfold c; linarith
  have hm : 0 ≤ m ∧ m ≤ 1 := by unfold m; constructor <;> linarith
  have hh : triad m a b = (e x,e y,e z) := by
    unfold triad m a b
    ring_nf
  rw [← hh]
  by_cases h1 : m ≤ 1/3
  · exact ⟨(⟨m,hm.1,h1⟩,⟨(a,b,c),ha,hb,hc,hs⟩),rfl⟩
  have ht : tag (triad (m-1/3) c a) = tag (triad m a b) := turn (by ring) (by linarith)
  by_cases h2 : m ≤ 2/3
  · exact ⟨(⟨m-1/3,by constructor <;> linarith⟩,⟨(c,a,b),hc,ha,hb,by dsimp; linarith⟩),ht⟩
  · refine ⟨(⟨m-2/3,by constructor <;> linarith⟩,⟨(b,c,a),hb,hc,ha,by dsimp; linarith⟩),?_⟩
    exact (turn (m := m-2/3) (a := b) (by ring) (by linarith)).trans ht

lemma cover (q : Triple) : ∃ p : Prism, tag (notes p) = tag q := by
  rcases q with ⟨d,f,g⟩
  obtain ⟨x,hx,hx',rfl⟩ := lift d 0
  obtain ⟨y,hy,hy',rfl⟩ := lift f 0
  obtain ⟨z,hz,hz',rfl⟩ := lift g 0
  have cases : (x ≤ y ∧ y ≤ z) ∨ (x ≤ z ∧ z ≤ y) ∨ (y ≤ x ∧ x ≤ z) ∨
      (y ≤ z ∧ z ≤ x) ∨ (z ≤ x ∧ x ≤ y) ∨ (z ≤ y ∧ y ≤ x) := by grind
  rcases cases with (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩) <;>
    obtain ⟨p,hp⟩ := sorted (by assumption) h k (by linarith) <;>
    refine ⟨p,hp.trans (Quotient.sound ?_)⟩ <;>
    change rearrange _ _ <;> simp [rearrange]

theorem prism :
    ∃ h : Quotient twist ≃ₜ Quotient unordered, ∀ p, h (Quotient.mk twist p) = tag (notes p) := by
  apply present twist unordered notes (by unfold notes triad; fun_prop) _ cover fibres
  have closed (f : Triple → Triple) (hf : Continuous f) :
      IsClosed {z : Triple × Triple | z.1 = f z.2} :=
    isClosed_eq continuous_fst (hf.comp continuous_snd)
  simp only [Quotient.eq]
  exact (closed id continuous_id).union
    ((closed (fun q => (q.1,q.2.2,q.2.1)) (by fun_prop)).union
    ((closed (fun q => (q.2.1,q.1,q.2.2)) (by fun_prop)).union
    ((closed (fun q => (q.2.1,q.2.2,q.1)) (by fun_prop)).union
    ((closed (fun q => (q.2.2,q.1,q.2.1)) (by fun_prop)).union
     (closed (fun q => (q.2.2,q.2.1,q.1)) (by fun_prop))))))

end Arche.Lessons.Astra.ClaimsGluingSpaces1.Triads
