import Arche.Lessons.Astra.ClaimsRotations1.Restrict

namespace Arche.Lessons.Astra.ClaimsRotations1.Ribbon

open Plane
noncomputable section
variable {G : Subgroup Motion}

def OneDirection (G : Subgroup Motion) :=
  ∃ u : ℂ, u ≠ 0 ∧ ∀ v ∈ shifts G, ∃ t : ℝ, v = (t:ℂ)*u

private def half (x : ℂ) : Motion := ⟨-1,2*x,by simp⟩

private lemma line (h : OneDirection G) {v : ℂ} (hv : v ∈ shifts G) (hn : v ≠ 0)
    (w : ℂ) (hw : w ∈ shifts G) : ∃ t : ℝ, w = (t:ℂ)*v := by
  obtain ⟨u,_,axes⟩ := h
  obtain ⟨a,ha⟩ := axes v hv
  obtain ⟨b,hb⟩ := axes w hw
  have ne : (a:ℂ) ≠ 0 := by intro e; exact hn (by rw [ha,e,zero_mul])
  exact ⟨b/a,by rw [ha,hb,Complex.ofReal_div,← mul_assoc,div_mul_cancel₀ _ ne]⟩

private lemma sign (h : OneDirection G) (ht : ∃ v ∈ shifts G, v ≠ 0)
    {g : Motion} (hg : g ∈ G) : g.rot = 1 ∨ g.rot = -1 := by
  obtain ⟨v,hv,hn⟩ := ht
  obtain ⟨t,he⟩ := line h hv hn _ (rotates hg hv)
  have e := mul_right_cancel₀ hn he
  have eq := g.unit
  rw [e, Complex.norm_real,Real.norm_eq_abs] at eq
  rw [e]
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht] at eq
    simp [eq]
  · rw [abs_of_nonpos ht] at eq
    simp [show t = -1 by linarith]

private lemma fixes (h : OneDirection G) (ht : ∃ v ∈ shifts G, v ≠ 0)
    {g : Motion} (hg : g ∈ G) {x : ℂ} (hx : g • x = x) : g = 1 ∨ g = half x := by
  rw [act] at hx
  rcases sign h ht hg with e | e
  · left
    ext1
    · exact e
    · rw [e,one_mul] at hx
      exact add_left_cancel (hx.trans (add_zero _).symm)
  · right
    ext1
    · exact e
    · rw [e] at hx
      change g.trans = 2*x
      linear_combination hx

private lemma ne (x : ℂ) : half x ≠ 1 := fun e =>
  (by norm_num : (-1:ℂ) ≠ 1) (congrArg Motion.rot e)

private lemma centre (h : OneDirection G) (ht : ∃ v ∈ shifts G, v ≠ 0)
    (x : ℂ) : Centre G x ↔ half x ∈ G := by
  constructor
  · rintro ⟨g,hg,hn,hx⟩
    rwa [← (fixes h ht hg hx).resolve_left hn]
  · exact fun hg => ⟨_,hg,ne x,by rw [act]; change (-1:ℂ) * x + 2*x = x; ring⟩

private lemma two (h : OneDirection G) (ht : ∃ v ∈ shifts G, v ≠ 0)
    (x : ℂ) (hx : Centre G x) : order G x = 2 := by
  let a : MulAction.stabilizer G x := ⟨⟨half x,(centre h ht x).mp hx⟩,by
    change (-1:ℂ)*x+2*x=x
    ring⟩
  let f (b : Bool) : MulAction.stabilizer G x := if b then a else 1
  have ha : a ≠ 1 := fun e =>
    ne x (congrArg (fun t : MulAction.stabilizer G x => t.val.val) e)
  have eq : Function.Bijective f := by
    constructor
    · intro b c
      cases b <;> cases c <;> simp [f,ha,Ne.symm ha]
    · intro g
      rcases fixes h ht g.val.property (x := x) g.property with e|e
      · exact ⟨false,Subtype.ext (Subtype.ext e.symm)⟩
      · exact ⟨true,Subtype.ext (Subtype.ext e.symm)⟩
  unfold order
  rw [← Nat.card_congr (Equiv.ofBijective f eq)]
  simp

private lemma others (h : OneDirection G) (ht : ∃ v ∈ shifts G, v ≠ 0)
    {c : ℂ} (hc : Centre G c) (x : ℂ) : Centre G x ↔ 2*(x-c) ∈ shifts G := by
  have hc' := (centre h ht c).mp hc
  rw [centre h ht]
  change half x ∈ G ↔ shift (2*(x-c)) ∈ G
  constructor
  · intro hx
    rw [show shift (2*(x-c)) = half x * half c by
      ext1 <;> simp [half] <;> ring]
    exact G.mul_mem hx hc'
  · intro hx
    rw [show half x = shift (2*(x-c)) * half c by
      ext1 <;> simp [half] <;> ring]
    exact G.mul_mem hx hc'

private lemma same (h : OneDirection G) (ht : ∃ v ∈ shifts G, v ≠ 0)
    {c : ℂ} (hc : Centre G c) (x : ℂ) : Same G c x ↔ x-c ∈ shifts G := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    change shift (g • c - c) ∈ G
    rcases sign h ht hg with e | e
    · rw [show shift (g • c - c) = g by ext1 <;> simp [act,e]]
      exact hg
    · rw [show shift (g • c - c) = g * half c by ext1 <;> simp [act,e,half] <;> ring]
      exact G.mul_mem hg ((centre h ht c).mp hc)
  · exact fun hx => ⟨shift (x-c),hx,by simp⟩
