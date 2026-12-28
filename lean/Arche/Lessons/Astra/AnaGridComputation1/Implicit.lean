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
    have hc : w (b+1) - 2*w b + w (b-1) ≤ 0 := by
      linarith [hb (b+1) (Finset.mem_univ _), hb (b-1) (Finset.mem_univ _)]
    linarith [hb j (Finset.mem_univ _), mul_nonpos_of_nonneg_of_nonpos hs.le hc]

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
  exact er.trans (le_of_eq (by ring))

lemma estimate {u : ℝ → ℝ → ℝ} {h k T M : ℝ} (U : Solution u T M)
    (hh : 0 < h) (hk : 0 < k) (hp : ∀ t ∈ Icc 0 T, ∀ x, u (x + N*h) t = u x t)
    (w : ℕ → ZMod N → ℝ) (h0 : w 0 = sample u h 0)
    (hw : ∀ n, lhs (k/h^2) (w (n+1)) = w n)
    (n : ℕ) (hn : n*k ≤ T) (j : ZMod N) :
    |w n j - sample u h (n*k) j| ≤ n*k*M*(k/2+h^2/12) := by
  induction n generalizing j with
  | zero => simp [h0]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at hn ⊢
    have hn0 : (0:ℝ) ≤ n*k := by positivity
    have ht : n*k ∈ Icc (0:ℝ) T := ⟨hn0,by linarith⟩
    have ht' : n*k+k ∈ Icc (0:ℝ) T := ⟨by positivity,hn⟩
    let e := w (n+1) - sample u h (n*k+k) (N := N)
    let v := lhs (k/h^2) e
    have hb (i : ZMod N) : |v i| ≤ (n*k+k)*M*(k/2+h^2/12) := by
      unfold v e
      rw [map_sub, hw, Pi.sub_apply]
      have hd := defect U hh hk ht ht' (hp _ ht') i
      rw [abs_sub_comm] at hd
      refine (abs_sub_le _ (sample u h (n*k) i) _).trans ?_
      exact (add_le_add (ih ht.2 i) hd).trans (le_of_eq (by ring))
    obtain ⟨a,b,ha,hb'⟩ := bounds (by positivity : 0 < k/h^2) v e rfl j
    exact abs_le.mpr ⟨(abs_le.mp (hb a)).1.trans ha,hb'.trans (abs_le.mp (hb b)).2⟩

theorem certificate (N : ℕ) [NeZero N] :
    (∀ s : ℝ, 0 < s → ∀ v : ZMod N → ℝ,
      (∃! w, lhs s w = v) ∧ ∀ w, lhs s w = v → ∀ j,
        Finset.univ.inf' Finset.univ_nonempty v ≤ w j ∧
        w j ≤ Finset.univ.sup' Finset.univ_nonempty v) ∧
    (∀ (u : ℝ → ℝ → ℝ) (T M h k : ℝ), Solution u T M → 0 < h → 0 < k →
      (∀ t ∈ Icc 0 T, ∀ x, u (x + N*h) t = u x t) →
      ∀ w : ℕ → ZMod N → ℝ, w 0 = sample u h 0 →
        (∀ n, lhs (k/h^2) (w (n+1)) = w n) →
        ∀ n : ℕ, n*k ≤ T → ∀ j : ZMod N,
          |w n j - u (j.val*h) (n*k)| ≤ n*k*M*(k/2+h^2/12)) := by
  refine ⟨?_,fun _ _ _ _ _ U hh hk hp => estimate U hh hk hp⟩
  intro s hs v
  constructor
  · obtain ⟨w,hw⟩ := (bijective hs).2 v
    exact ⟨w,hw,fun _ h => (bijective hs).1 (h.trans hw.symm)⟩
  · intro w hw j
    obtain ⟨a,b,ha,hb⟩ := bounds hs v w hw j
    exact ⟨(Finset.inf'_le v (Finset.mem_univ a)).trans ha,
      hb.trans (Finset.le_sup' v (Finset.mem_univ b))⟩

end
end Arche.Lessons.Astra.AnaGridComputation1.Implicit
