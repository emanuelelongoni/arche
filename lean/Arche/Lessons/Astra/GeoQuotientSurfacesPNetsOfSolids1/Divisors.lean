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
  · simp [point,patch,show j ≤ i by omega]
  · simp [point]
  · simp [point,patch, gt.ne',show ¬ j ≤ i by omega,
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

lemma exceptional {n : ℕ} (hn : 2 ≤ n) (z : Z) :
    z ∈ Y n ∧ proj n z = 0 ↔ ∃ i, 0 < i ∧ i < n ∧ z ∈ E n i := by
  by_cases hy : z ∈ Y n
  · obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hy
    rw [and_iff_right (show patch k (a,b) ∈ Y n from ⟨k,hk,_,rfl⟩), formula hk]
    simp only [Prod.mk_eq_zero, axes hk]
    constructor
    · rintro ⟨ha,hb,hab⟩
      rcases mul_eq_zero.mp hab with h|h
      · subst a
        by_cases e : k = 0
        · subst k
          simp at hb
          exact ⟨1,by omega,by omega,Or.inr ⟨rfl,hb⟩⟩
        exact ⟨k,by omega,hk,Or.inl ⟨rfl,rfl⟩⟩
      · subst b
        by_cases e : k+1 = n
        · rw [show n-k-1 = 0 by omega,pow_zero,mul_one] at ha
          exact ⟨k,by omega,hk,Or.inl ⟨rfl,ha⟩⟩
        exact ⟨k+1,by omega,by omega,Or.inr ⟨rfl,rfl⟩⟩
    · rintro ⟨i,hi,hin,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
      · simp [zero_pow hi.ne']
      · simp [zero_pow (show n-k-1 ≠ 0 by omega)]
  · exact iff_of_false (fun h => hy h.1) (fun ⟨_,_,_,e⟩ => hy e.1)

lemma incidence {n i j : ℕ} (h : i < j) (hj : j ≤ n) :
    E n i ∩ E n j = if j = i+1 then {patch i (0,0)} else ∅ := by
  ext z
  constructor
  · rintro ⟨hi,hj'⟩
    obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hi.1
    rw [axes hk] at hi hj'
    rcases hi with ⟨rfl,h1⟩|⟨rfl,h1⟩ <;> rcases hj' with ⟨rfl,h2⟩|⟨rfl,h2⟩ <;> try omega
    simp [show a = 0 from h1,show b = 0 from h2]
  split
  · rintro rfl
    simp [axes (show i < n by omega), *]
  exact False.elim

lemma closed {n i : ℕ} : IsClosed ((Subtype.val : Y n → Z) ⁻¹' E n i) := by
  have e : (Subtype.val : Y n → Z) ⁻¹' E n i =
      (Subtype.val : Y n → Z) ⁻¹' range (point i) := by
    ext z
    exact and_iff_right z.property
  rw [e]
  exact (isCompact_range (param i).1).isClosed.preimage continuous_subtypeVal

lemma neighbor (k : ℕ) (a b : ℂ) :
    patch k (a,b) ∈ domain (k+1) ↔ a ≠ 0 := by
  constructor
  · intro h ha
    apply h.2
    simp [ha]
  · intro ha
    rw [step k a b ha]
    exact inside _ _

lemma ends {n : ℕ} (hn : 2 ≤ n) :
    E n 0 = range (fun b : ℂ => patch 0 (0,b)) ∧
    E n n = range (fun a : ℂ => patch (n-1) (a,0)) ∧
    (∀ b : ℂ, proj n (patch 0 (0,b)) = (0,b,0)) ∧
    (∀ a : ℂ, proj n (patch (n-1) (a,0)) = (a,0,0)) := by
  refine ⟨?_,?_,?_,?_⟩
  · ext z
    constructor
    · intro hz
      obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hz.1
      rcases (axes hk _ _).mp hz with ⟨rfl,h⟩ | ⟨h,_⟩
      · exact ⟨b,by rw [show a = 0 from h]⟩
      omega
    · rintro ⟨b,rfl⟩
      exact (axes (show 0 < n by omega) _ _).mpr (Or.inl ⟨rfl,rfl⟩)
  · ext z
    constructor
    · intro hz
      obtain ⟨k,hk,⟨a,b⟩,rfl⟩ := hz.1
      rcases (axes hk _ _).mp hz with ⟨h,_⟩ | ⟨e,h⟩
      · omega
      exact ⟨a,by rw [show b = 0 from h,show n-1 = k by omega]⟩
    · rintro ⟨a,rfl⟩
      exact (axes (show n-1 < n by omega) _ _).mpr (Or.inr ⟨by omega,rfl⟩)
  · intro b; simp [formula (show 0 < n by omega)]
  · intro a; simp [formula (show n-1 < n by omega),show n-(n-1)-1=0 by omega]

/-- On the two standard affine pieces of the projective line, the parametrization
has coordinate derivatives (1,0) and (0,1). -/
def Line (n k : ℕ) : Prop :=
  E n (k+1) = range (point (k+1)) ∧
  Continuous (point (k+1)) ∧ Function.Injective (point (k+1)) ∧
  (∀ a : ℂ, point (k+1) a = patch k (a,0) ∧
    HasDerivAt (fun x : ℂ => coords k (point (k+1) x)) ((1,0) : P) a) ∧
  (∀ b : ℂ, point (k+1) (Arche.Lessons.RiemannSurfaces.Shared.flip b) =
    patch (k+1) (0,b) ∧
    HasDerivAt (fun x : ℂ => coords (k+1)
      (point (k+1) (Arche.Lessons.RiemannSurfaces.Shared.flip x))) ((0,1) : P) b)

lemma line {n k : ℕ} (hk : k+1 < n) : Line n k := by
  refine ⟨allPoints (by omega) hk,(param _).1,(param _).2,fun a => ⟨left _ _,?_⟩,
    fun b => ⟨right _ _,?_⟩⟩
  · simp only [left,recover]
    exact (hasDerivAt_id' a).prodMk (hasDerivAt_const _ _)
  · simp only [right,recover]
    exact (hasDerivAt_const _ _).prodMk (hasDerivAt_id' b)

lemma chart {n k : ℕ} (hk : k < n) : range (patch k) = Y n ∩ domain k := by
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨⟨k,hk,p,rfl⟩,inside _ _⟩
  · rintro ⟨hz,hd⟩
    exact ⟨_,inverse k hz hd⟩

/-- The surface charts, their transitions, the exceptional chain and its two
noncompact end curves. The zero-based chart k is U_{k+1}. -/
def Geometry (n : ℕ) : Prop :=
  T2Space (Y n) ∧
  (∀ z ∈ Y n, ∃ k < n, z ∈ domain k) ∧
  (∀ k < n, IsOpen (domain k) ∧ range (patch k) = Y n ∩ domain k ∧
    Continuous (patch k) ∧ ContinuousOn (coords k) (domain k) ∧
    (∀ p, coords k (patch k p) = p) ∧
    (∀ z ∈ Y n ∩ domain k, patch k (coords k z) = z) ∧
    (∀ i < n, ∀ p, patch k p ∈ domain i → DifferentiableAt ℂ (coords i ∘ patch k) p)) ∧
  (∀ k, k+1 < n → ∀ a b : ℂ, (patch k (a,b) ∈ domain (k+1) ↔ a ≠ 0) ∧
    (a ≠ 0 → patch k (a,b) = patch (k+1) (a^2*b,a⁻¹))) ∧
  (∀ z, z ∈ Y n ∧ proj n z = 0 ↔ ∃ i, 0 < i ∧ i < n ∧ z ∈ E n i) ∧
  (∀ k, k+1 < n → Line n k) ∧
  (∀ k < n, ∀ i p, patch k p ∈ E n i ↔ (i = k ∧ p.1 = 0) ∨ (i = k+1 ∧ p.2 = 0)) ∧
  (∀ i j, i < j → j ≤ n → E n i ∩ E n j =
    if j = i+1 then {patch i (0,0)} else ∅) ∧
  (∀ i j k, i < j → j < k → k ≤ n → E n i ∩ E n j ∩ E n k = ∅) ∧
  (∀ i, IsClosed ((Subtype.val : Y n → Z) ⁻¹' E n i)) ∧
  E n 0 = range (fun b : ℂ => patch 0 (0,b)) ∧
  E n n = range (fun a : ℂ => patch (n-1) (a,0)) ∧
  (∀ b : ℂ, proj n (patch 0 (0,b)) = (0,b,0)) ∧
  (∀ a : ℂ, proj n (patch (n-1) (a,0)) = (a,0,0))

theorem geometry {n : ℕ} (hn : 2 ≤ n) : Geometry n := by
  refine ⟨inferInstance,?_,fun k hk => ⟨open_domain _,chart hk,continuous_patch _,
    continuous_coords _, recover _,fun _ hz => inverse k hz.1 hz.2,
    fun i _ p => overlap i k p⟩,fun k _ a b => ⟨neighbor _ _ _,step k a b⟩,
    exceptional hn,fun _ => line,fun _ hk => axes hk,fun _ _ => incidence,?_,
    fun _ => closed,ends hn⟩
  · rintro _ ⟨k,hk,p,rfl⟩
    exact ⟨k,hk,inside k p⟩
  intro i j k hij hjk hk
  apply eq_empty_of_subset_empty
  have e := incidence (by omega : i < k) hk
  rw [ite_eq_right (by omega : ¬ k = i+1)] at e
  rw [← e]
  exact fun _ h => ⟨h.1.1,h.2⟩

end
end Arche.Lessons.Astra.GeoQuotientSurfacesPNetsOfSolids1.Divisors
