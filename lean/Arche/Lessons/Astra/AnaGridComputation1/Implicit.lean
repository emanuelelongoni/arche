import Arche.Lessons.Astra.AnaGridComputation1.Shared

namespace Arche.Lessons.Astra.AnaGridComputation1.Implicit
open Shared Set
noncomputable section

variable {N : ℕ} [NeZero N]

def lhs (s : ℝ) : (ZMod N → ℝ) →ₗ[ℝ] (ZMod N → ℝ) where
  toFun w j := w j - s * (w (j+1) - 2*w j + w (j-1))
  map_add' u v := by ext; simp; ring
  map_smul' a u := by ext; simp; ring

lemma bounds {s : ℝ} (hs : 0 < s) (v w : ZMod N → ℝ) (hw : lhs s w = v)
    (j : ZMod N) : ∃ a b, v a ≤ w j ∧ w j ≤ v b := by
  obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  refine ⟨a,b,?_,?_⟩
  · rw [← hw]
    change w a - s * (w (a+1) - 2*w a + w (a-1)) ≤ w j
    refine (sub_le_self _ (mul_nonneg hs.le ?_)).trans (ha j (Finset.mem_univ _))
    linarith [ha (a+1) (Finset.mem_univ _), ha (a-1) (Finset.mem_univ _)]
  · rw [← hw]
    change w j ≤ w b - s * (w (b+1) - 2*w b + w (b-1))
    refine (hb j (Finset.mem_univ _)).trans (le_sub_self_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos hs.le ?_))
    linarith [hb (b+1) (Finset.mem_univ _), hb (b-1) (Finset.mem_univ _)]

lemma bijective {s : ℝ} (hs : 0 < s) :
    Function.Bijective (lhs (N := N) s) := by
  have hinj : Function.Injective (lhs (N := N) s) := by
    intro u v h
    have hz : lhs s (u-v) = 0 := by rw [map_sub,h,sub_self]
    apply sub_eq_zero.mp
    ext j
    obtain ⟨a,b,ha,hb⟩ := bounds hs _ _ hz j
    exact le_antisymm hb ha
  exact ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩

def sample (u : ℝ → ℝ → ℝ) (h t : ℝ) (j : ZMod N) := u (j.val*h) t

lemma periodic {u : ℝ → ℝ → ℝ} {h t : ℝ}
    (hp : ∀ x, u (x + N*h) t = u x t) (i : ℤ) :
    sample u h t (i : ZMod N) = u (i*h) t := by
  have hd : (N : ℤ) ∣ ((i : ZMod N).val : ℤ) - i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨l,hl⟩ := hd
  have he : ((i : ZMod N).val : ℝ) - i = N * (l : ℝ) := by exact_mod_cast hl
  have hf : Function.Periodic (fun x => u x t) (N*h) := hp
  unfold sample
  rw [show ((i : ZMod N).val : ℝ)*h = i*h + l • ((N:ℝ)*h) by
    rw [zsmul_eq_mul]; linear_combination h*he]
  exact hf.zsmul l _

lemma defect {u : ℝ → ℝ → ℝ} {h k t T M : ℝ} (U : Solution u T M)
    (hh : 0 < h) (hk : 0 < k) (ht : t ∈ Icc 0 T) (ht' : t+k ∈ Icc 0 T)
    (hp : ∀ x, u (x + N*h) (t+k) = u x (t+k)) (j : ZMod N) :
    |lhs (k/h^2) (sample u h (t+k)) j - sample u h t j| ≤ k*M*(k/2+h^2/12) := by
  have hplus : sample u h (t+k) (j+1) = u (j.val*h+h) (t+k) := by
    simpa [ZMod.natCast_zmod_val,add_mul] using periodic hp ((j.val : ℤ)+1)
  have hminus : sample u h (t+k) (j-1) = u (j.val*h-h) (t+k) := by
    simpa [ZMod.natCast_zmod_val,sub_mul] using periodic hp ((j.val : ℤ)-1)
  have er := residual U (j.val*h) (t+k) t h hh ht' ht (by linarith)
  rw [show t-(t+k) = -k by ring, abs_neg, abs_of_pos hk, neg_div, neg_mul,
    ← sub_eq_add_neg] at er
  change |sample u h (t+k) j - k/h^2 * (sample u h (t+k) (j+1) -
    2*sample u h (t+k) j + sample u h (t+k) (j-1)) - sample u h t j| ≤ _
  rw [hplus,hminus,abs_sub_comm]
  exact er.trans (by ring_nf)
