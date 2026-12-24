import Mathlib

namespace Arche.Lessons.PlaneGeometry.Pappus
variable {K : Type*} [DivisionRing K]

-- Coordinates in the ordered basis given by the two distinct lines.
def direction (a b : K) : Set (K × K) :=
  Set.range fun t : K => t • (a, -b)

lemma parallel {a b c d : K} (hc : c ≠ 0) :
    direction a b = direction c d ↔ ∃ l, c = l*a ∧ d = l*b := by
  constructor
  · intro h
    have mem : (c,-d) ∈ direction c d := ⟨1, one_smul _ _⟩
    rw [← h] at mem
    obtain ⟨l, hl⟩ := mem
    change (l*a,l*(-b)) = (c,-d) at hl
    simp only [Prod.mk.injEq, mul_neg, neg_inj] at hl
    exact ⟨l, hl.1.symm, hl.2.symm⟩
  · rintro ⟨l,rfl,rfl⟩
    have hn : l ≠ 0 := left_ne_zero_of_mul hc
    have eq : (l*a,-(l*b)) = l • (a,-b) := by
      change (_,_) = (l*a,l*(-b))
      rw [mul_neg]
    unfold direction
    rw [eq]
    ext p
    constructor
    · rintro ⟨t,rfl⟩
      exact ⟨t/l, by dsimp only; rw [smul_smul, div_mul_cancel₀ _ hn]⟩
    · rintro ⟨t,rfl⟩
      exact ⟨t*l, by dsimp only; rw [smul_smul]⟩

def configuration (K : Type*) [DivisionRing K] : Prop :=
  ∀ a b c u v w : K, a ≠ 0 → b ≠ 0 → c ≠ 0 → u ≠ 0 → v ≠ 0 → w ≠ 0 →
    direction a v = direction b u → direction b w = direction c v →
    direction a w = direction c u

-- The universal figure in coordinates on its two axes.
lemma axes : configuration K ↔ ∀ l m : K, l*m = m*l := by
  have compose (a b c u v w : K) (hb : b ≠ 0) (hc : c ≠ 0)
      (h : direction a v = direction b u) (k : direction b w = direction c v) :
      ∃ l m : K, c = m*l*a ∧ u = l*m*w := by
    obtain ⟨l,hl,hu⟩ := (parallel hb).mp h
    obtain ⟨m,hm,hv⟩ := (parallel hc).mp k
    exact ⟨l,m, by rw [hm,hl,mul_assoc], by rw [hu,hv,mul_assoc]⟩
  constructor
  · intro h l m
    by_cases hl : l = 0
    · simp [hl]
    by_cases hm : m = 0
    · simp [hm]
    have hn := mul_ne_zero hm hl
    have result := h 1 l (m*l) (l*m) m 1 one_ne_zero hl hn (mul_ne_zero hl hm)
      hm one_ne_zero ((parallel hl).mpr ⟨l, by simp, rfl⟩)
      ((parallel hn).mpr ⟨m,rfl,by simp⟩)
    obtain ⟨n,hc,hu⟩ := (parallel hn).mp result
    exact hu.trans hc.symm
  · intro comm a b c u v w _ hb hc _ _ _ h k
    obtain ⟨l,m,hc',hu⟩ := compose a b c u v w hb hc h k
    exact (parallel hc).mpr ⟨m*l,hc',by rw [hu,comm l m]⟩

-- A frame assigns the two standard generators to arbitrary generators of
-- the two distinct lines. The whole left span is transported by the frame.
def spanOf (p q : K × K) := Set.range fun t : K => t • (p-q)

lemma transport (T : (K × K) ≃ₗ[K] (K × K)) (a b : K) :
    spanOf (T (a,0)) (T (0,b)) = T '' direction a b := by
  unfold spanOf direction
  rw [← Set.range_comp]
  congr 1
  funext t
  simp [Function.comp,← map_sub,← map_smul]

def allFrames (K : Type*) [DivisionRing K] : Prop :=
  ∀ (T : (K × K) ≃ₗ[K] (K × K)) (a b c u v w : K),
    a ≠ 0 → b ≠ 0 → c ≠ 0 → u ≠ 0 → v ≠ 0 → w ≠ 0 →
    spanOf (T (a,0)) (T (0,v)) = spanOf (T (b,0)) (T (0,u)) →
    spanOf (T (b,0)) (T (0,w)) = spanOf (T (c,0)) (T (0,v)) →
    spanOf (T (a,0)) (T (0,w)) = spanOf (T (c,0)) (T (0,u))

/-- geo.plane.pappus.proof. For every choice of axes the two parallels
imply the third exactly when the division ring is commutative. -/
theorem pappus : allFrames K ↔ ∀ l m : K, l*m = m*l := by
  rw [← axes]
  have changeFrame (T : (K × K) ≃ₗ[K] (K × K)) (a b c d : K) :
      spanOf (T (a,0)) (T (0,b)) = spanOf (T (c,0)) (T (0,d)) ↔
      direction a b = direction c d := by
    rw [transport,transport]
    exact (Set.image_injective.mpr T.injective).eq_iff
  unfold allFrames
  simp only [changeFrame]
  exact ⟨fun h => h (LinearEquiv.refl K _),fun h _ => h⟩

end Arche.Lessons.PlaneGeometry.Pappus
