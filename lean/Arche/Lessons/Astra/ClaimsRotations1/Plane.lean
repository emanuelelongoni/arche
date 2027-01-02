import Mathlib

namespace Arche.Lessons.Astra.ClaimsRotations1.Plane

noncomputable section

@[ext]
structure Motion where
  rot : ℂ
  trans : ℂ
  unit : ‖rot‖ = 1

lemma Motion.nz (g : Motion) : g.rot ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [g.unit]; exact one_ne_zero)

instance : One Motion := ⟨⟨1,0,norm_one⟩⟩
instance : Mul Motion := ⟨fun g h =>
  ⟨g.rot * h.rot, g.rot * h.trans + g.trans, by rw [norm_mul, g.unit, h.unit, one_mul]⟩⟩
instance : Inv Motion := ⟨fun g =>
  ⟨g.rot⁻¹, -g.rot⁻¹ * g.trans, by rw [norm_inv, g.unit, inv_one]⟩⟩

@[simp] lemma rot_one : (1 : Motion).rot = 1 := rfl
@[simp] lemma trans_one : (1 : Motion).trans = 0 := rfl
@[simp] lemma rot_mul (g h : Motion) : (g * h).rot = g.rot * h.rot := rfl
@[simp] lemma trans_mul (g h : Motion) : (g * h).trans = g.rot * h.trans + g.trans := rfl
@[simp] lemma rot_inv (g : Motion) : (g⁻¹).rot = g.rot⁻¹ := rfl
@[simp] lemma trans_inv (g : Motion) : (g⁻¹).trans = -g.rot⁻¹ * g.trans := rfl

instance : Group Motion where
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  mul_assoc g h k := by ext1 <;> simp <;> ring
  inv_mul_cancel g := by ext1 <;> simp [g.nz]

instance : MulAction Motion ℂ where
  smul g x := g.rot * x + g.trans
  one_smul x := by change (1:ℂ) * x + 0 = x; ring
  mul_smul g h x := by
    change g.rot * h.rot * x + (g.rot * h.trans + g.trans) =
      g.rot * (h.rot * x + h.trans) + g.trans
    ring

lemma act (g : Motion) (x : ℂ) : g • x = g.rot * x + g.trans := rfl
def rotation : Motion →* ℂ := ⟨⟨Motion.rot,rfl⟩,fun _ _ => rfl⟩
@[simp] lemma rot_pow (g : Motion) (n : ℕ) : (g^n).rot = g.rot^n := map_pow rotation g n

def shift (v : ℂ) : Motion := ⟨1,v,norm_one⟩
@[simp] lemma rot_shift (v : ℂ) : (shift v).rot = 1 := rfl
@[simp] lemma trans_shift (v : ℂ) : (shift v).trans = v := rfl
@[simp] lemma shift_act (v x : ℂ) : shift v • x = x + v := by simp [act]
lemma shift_add (v w : ℂ) : shift (v+w) = shift v * shift w := by ext1 <;> simp [add_comm]
lemma shift_neg (v : ℂ) : shift (-v) = (shift v)⁻¹ := by ext1 <;> simp

def shifts (G : Subgroup Motion) : AddSubgroup ℂ where
  carrier := {v | shift v ∈ G}
  zero_mem' := G.one_mem
  add_mem' {v w} hv hw := by
    change shift (v+w) ∈ G
    rw [shift_add]; exact G.mul_mem hv hw
  neg_mem' {v} hv := by
    change shift (-v) ∈ G
    rw [shift_neg]; exact G.inv_mem hv

def Tidy (G : Subgroup Motion) :=
  ∀ x : ℂ, ∀ R : ℝ, {g : Motion | g ∈ G ∧ ‖g • x - x‖ < R}.Finite

def Centre (G : Subgroup Motion) (x : ℂ) :=
  ∃ g ∈ G, g ≠ (1:Motion) ∧ g • x = x

def Same (G : Subgroup Motion) (x y : ℂ) := ∃ g ∈ G, g • x = y
def order (G : Subgroup Motion) (x : ℂ) := Nat.card (MulAction.stabilizer G x)

variable {G : Subgroup Motion}
lemma rotates {g : Motion} (hg : g ∈ G) {v : ℂ} (hv : v ∈ shifts G) :
    g.rot * v ∈ shifts G := by
  have eq : shift (g.rot * v) = g * shift v * g⁻¹ := by
    ext1 <;> simp [g.nz, mul_neg]
  change shift (g.rot * v) ∈ G
  rw [eq]
  exact G.mul_mem (G.mul_mem hg hv) (G.inv_mem hg)

lemma finite_shifts (h : Tidy G) (r : ℝ) :
    {w : ℂ | w ∈ shifts G ∧ ‖w‖ ≤ r}.Finite := by
  refine ((h 0 (r+1)).image Motion.trans).subset ?_
  rintro w ⟨hw,hl⟩
  exact ⟨shift w,⟨hw, by simp; linarith⟩,rfl⟩

lemma shortest (h : Tidy G) (ht : ∃ v ∈ shifts G, v ≠ 0) :
    ∃ v ∈ shifts G, v ≠ 0 ∧ ∀ w ∈ shifts G, w ≠ 0 → ‖v‖ ≤ ‖w‖ := by
  obtain ⟨v,hv,hn⟩ := ht
  let S := {w : ℂ | w ∈ shifts G ∧ ‖w‖ ≤ ‖v‖ ∧ w ≠ 0}
  have fin : S.Finite := (finite_shifts h ‖v‖).subset fun _ hw => ⟨hw.1,hw.2.1⟩
  have : Nonempty S := ⟨⟨v,hv,le_rfl,hn⟩⟩
  have : Finite S := fin
  obtain ⟨w,least⟩ := Finite.exists_min (fun x : S => ‖x.val‖)
  refine ⟨w.val,w.property.1,w.property.2.2,fun u hu un => ?_⟩
  by_contra! less
  exact less.not_ge (least ⟨u,hu,less.le.trans w.property.2.1,un⟩)

lemma finite_rot (h : Tidy G) (ht : ∃ v ∈ shifts G, v ≠ 0) :
    (Motion.rot '' (G : Set Motion)).Finite := by
  obtain ⟨v,hv,hn⟩ := ht
  refine ((finite_shifts h ‖v‖).image (fun x => x/v)).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_,⟨rotates hg hv, by rw [norm_mul,g.unit,one_mul]⟩,mul_div_cancel_right₀ _ hn⟩

end
end Arche.Lessons.Astra.ClaimsRotations1.Plane
