import Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Atlas

namespace Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Divisors
open Atlas OnePoint Set Arche.Lessons.RiemannSurfaces.Shared
noncomputable section

/-- Only λᵢ varies on the i-th line. -/
def point (i : ℕ) (u : OnePoint ℂ) : Z :=
  (0, fun j => if j < i then ∞ else if j = i then u else ((0 : ℂ) : OnePoint ℂ))

def E (n i : ℕ) := Y n ∩ range (point i)

lemma param (i : ℕ) : Continuous (point i) ∧ Function.Injective (point i) := by
  constructor
  · refine continuous_const.prodMk (continuous_pi fun j => ?_)
    split
    · exact continuous_const
    split
    · exact continuous_id
    · exact continuous_const
  intro u v e
  simpa [point] using congrFun (congrArg Prod.snd e) i

lemma left (i : ℕ) (a : ℂ) : point (i+1) a = patch i (a,0) := by
  apply Prod.ext (by simp [point,patch])
  funext j
  rcases lt_trichotomy j (i+1) with lt|rfl|gt
  · simp [point,patch,lt,show j ≤ i by omega]
  · simp [point]
  · simp [point,patch,not_lt.mpr gt.le, gt.ne',show ¬ j ≤ i by omega,
      zero_pow (show j-i-1 ≠ 0 by omega)]

lemma right (i : ℕ) (b : ℂ) :
    point i (Arche.Lessons.RiemannSurfaces.Shared.flip b) = patch i (0,b) := by
  apply Prod.ext (by simp [point,patch])
  funext j
  rcases lt_trichotomy j i with lt|rfl|gt
  · simp [point,patch,lt,lt.le, zero_pow (show i-j ≠ 0 by omega)]
  · simp [point]
  · simp [point,patch,not_lt.mpr gt.le,gt.ne',not_le.mpr gt]

lemma allPoints {n i : ℕ} (hi : 0 < i) (hin : i < n) :
    E n i = range (point i) := by
  apply inter_eq_self_of_subset_right
  rintro _ ⟨u,rfl⟩
  induction u using OnePoint.rec with
  | infty => exact ⟨i,hin,(0,0),by rw [← right, flip_zero]⟩
  | coe a =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact ⟨k,by omega,(a,0),(left k a).symm⟩

lemma axes {n k : ℕ} (hk : k < n) (i : ℕ) (p : P) :
    patch k p ∈ E n i ↔ (i = k ∧ p.1 = 0) ∨ (i = k+1 ∧ p.2 = 0) := by
  constructor
  · rintro ⟨_,u,e⟩
    have d := inside k p
    rw [← e] at d
    rcases lt_trichotomy i k with lt|rfl|gt
    · exact (d.2 (by simp [point,not_lt.mpr lt.le,lt.ne'])).elim
    · left; refine ⟨rfl,?_⟩
      have := congrFun (congrArg Prod.snd e) (i+1)
      simpa [point,eq_comm] using this
    by_cases h : i = k+1
    · subst i; right; refine ⟨rfl,?_⟩
      have := congrArg Arche.Lessons.RiemannSurfaces.Shared.flip (congrFun (congrArg Prod.snd e) k)
      simpa [point,Arche.Lessons.RiemannSurfaces.Shared.flip_flip,eq_comm] using this
    exact (d.1 (by simp [point,show k+1 < i by omega])).elim
  · refine fun h => ⟨⟨k,hk,p,rfl⟩,?_⟩
    obtain ⟨a,b⟩ := p
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
    · change a = 0 at h; subst a; exact ⟨_, right _ _⟩
    · change b = 0 at h; subst b; exact ⟨_, left _ _⟩
