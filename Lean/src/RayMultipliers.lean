import Helmholtz.RayCompactness

/-!
Lemma 5.5, lines 1659–1678. Classification C.
Bounded Fourier multipliers acting on the same complex L² space,
regarded as a real Hilbert space as in RayCompactness.
-/
noncomputable section
namespace Helmholtz.Interfaces.RayCompactness
open Helmholtz.Data MeasureTheory Set Filter
open scoped Topology

structure Factor where
  symbol : Plane → ℝ
  measurable : Measurable symbol
  bound : ∀ ξ, |symbol ξ| ≤ 1

def Factor.raw (m : Factor) (v : State) (ξ : Plane) : ℂ := m.symbol ξ • v ξ

theorem Factor.mem (m : Factor) (v : State) : MemLp (m.raw v) 2 volume := by
  have hv := (Lp.stronglyMeasurable v).measurable
  refine (Lp.memLp v).of_le (m.measurable.smul hv).aestronglyMeasurable ?_
  filter_upwards with ξ
  rw [Factor.raw,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.bound ξ)

def Factor.run (m : Factor) (v : State) := (m.mem v).toLp _

theorem Factor.ae (m : Factor) (v : State) :
    ⇑(m.run v) =ᵐ[volume] m.raw v := (m.mem v).coeFn_toLp

theorem Factor.contract (m : Factor) (v : State) : ‖m.run v‖ ≤ ‖v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [m.ae v] with ξ h
  rw [h,Factor.raw,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.bound ξ)

def Factor.linear (m : Factor) : State →ₗ[ℝ] State where
  toFun := m.run
  map_add' := by
    intro v w
    apply Lp.ext
    filter_upwards [m.ae (v+w),m.ae v,m.ae w,Lp.coeFn_add v w,
      Lp.coeFn_add (m.run v) (m.run w)] with ξ h hv hw ha hb
    rw [h,hb,Pi.add_apply,hv,hw,Factor.raw,ha,Pi.add_apply,smul_add] <;> rfl
  map_smul' := by
    intro c v
    change m.run (c • v) = c • m.run v
    apply Lp.ext
    filter_upwards [m.ae (c • v),m.ae v,Lp.coeFn_smul c v,Lp.coeFn_smul c (m.run v)]
      with ξ h hv ha hb
    rw [h,hb,Pi.smul_apply,hv,Factor.raw,ha,Pi.smul_apply,Factor.raw,smul_comm]

def Factor.op (m : Factor) : State →L[ℝ] State :=
  m.linear.mkContinuous 1 (by intro v; rw [one_mul]; exact m.contract v)

theorem Factor.op_ae (m : Factor) (v : State) :
    ⇑(m.op v) =ᵐ[volume] fun ξ => m.symbol ξ • v ξ := m.ae v

theorem Factor.symm (m : Factor) (v w : State) :
    inner ℝ (m.op v) w = inner ℝ v (m.op w) := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [m.op_ae v,m.op_ae w] with ξ hv hw
  rw [hv,hw,real_inner_smul_left,real_inner_smul_right]

theorem Factor.comm (m n : Factor) (v : State) :
    m.op (n.op v) = n.op (m.op v) := by
  apply Lp.ext
  filter_upwards [m.op_ae (n.op v),n.op_ae (m.op v),m.op_ae v,n.op_ae v]
    with ξ ha hb hv hw
  rw [ha,hb,hv,hw,smul_comm]

def low : Factor where
  symbol := fun ξ => (weight ξ)⁻¹
  measurable := weight_continuous.measurable.inv
  bound := by
    intro ξ
    rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le (weight_one ξ)))]
    exact inv_le_one_of_one_le₀ (weight_one ξ)

theorem low_freq (v : Contrast) : low.op (freq v) = down v := by
  apply Lp.ext
  exact (low.op_ae (freq v)).trans (down_ae v).symm

theorem low_injective : Function.Injective low.op := by
  intro v w h
  have he : ⇑(low.op v) =ᵐ[volume] ⇑(low.op w) := by rw [h] <;> exact Filter.EventuallyEq.rfl
  apply Lp.ext
  filter_upwards [low.op_ae v,low.op_ae w,he] with ξ hv hw hh
  have hn : (weight ξ) ≠ 0 := (zero_lt_one.trans_le (weight_one ξ)).ne'
  have he' : (weight ξ)⁻¹ • v ξ = (weight ξ)⁻¹ • w ξ := hv.symm.trans (hh.trans hw)
  simpa only [smul_inv_smul₀ hn] using congrArg (fun y : ℂ => weight ξ • y) he'

theorem plane_square (ξ : Plane) : (ξ 0)^2 + (ξ 1)^2 = ‖ξ‖^2 := by
  simpa only [PiLp.inner_apply,Fin.sum_univ_two,Real.inner_apply,pow_two] using
    real_inner_self_eq_norm_sq ξ

/-- The phase factor i and the normalization 2π are removed before
using these real directional multipliers. At zero the symbol is set to zero. -/
def dirFactor (j : Fin 2) : Factor where
  symbol := fun ξ => ξ j / ‖ξ‖
  measurable := by fun_prop
  bound := by
    intro ξ
    by_cases h : ξ = 0
    · simp [h]
    rw [abs_div,abs_of_nonneg (norm_nonneg _),div_le_iff₀ (norm_pos_iff.mpr h),one_mul]
    fin_cases j
    · change |ξ 0| ≤ ‖ξ‖
      nlinarith [plane_square ξ,sq_nonneg (ξ 1),sq_abs (ξ 0),norm_nonneg ξ]
    · change |ξ 1| ≤ ‖ξ‖
      nlinarith [plane_square ξ,sq_nonneg (ξ 0),sq_abs (ξ 1),norm_nonneg ξ]

theorem directional_resolution (v : State) :
    (dirFactor 0).op ((dirFactor 0).op v) +
    (dirFactor 1).op ((dirFactor 1).op v) = v := by
  let A := dirFactor 0
  let B := dirFactor 1
  have hn : ∀ᵐ ξ ∂(volume : Measure Plane), ξ ≠ 0 := by simp [ae_iff]
  apply Lp.ext
  filter_upwards [hn,Lp.coeFn_add (A.op (A.op v)) (B.op (B.op v)),
    A.op_ae (A.op v),B.op_ae (B.op v),A.op_ae v,B.op_ae v]
    with ξ hz hs hA hB ha hb
  rw [hs,Pi.add_apply,hA,hB,ha,hb,smul_smul,smul_smul,← add_smul]
  have hnorm := (norm_pos_iff.mpr hz).ne'
  have he : A.symbol ξ * A.symbol ξ + B.symbol ξ * B.symbol ξ = 1 := by
    change ξ 0 / ‖ξ‖ * (ξ 0 / ‖ξ‖) + ξ 1 / ‖ξ‖ * (ξ 1 / ‖ξ‖) = 1
    field_simp
    <;> nlinarith [plane_square ξ]
  rw [he,one_smul]

/-- If both normalized Riesz derivatives have L² representatives,
the original weighted distribution also has an L² representative. -/
theorem reconstruct_directions (u : State) (g : Fin 2 → State)
    (hg : ∀ j, (dirFactor j).op u = low.op (g j)) :
    u = low.op ((dirFactor 0).op (g 0) + (dirFactor 1).op (g 1)) := by
  calc
    _ = (dirFactor 0).op ((dirFactor 0).op u) +
        (dirFactor 1).op ((dirFactor 1).op u) := (directional_resolution u).symm
    _ = _ := by
      rw [hg,hg,(dirFactor 0).comm low,(dirFactor 1).comm low,map_add]

#print axioms Factor.mem
#print axioms Factor.ae
#print axioms Factor.contract
#print axioms Factor.op_ae
#print axioms Factor.symm
#print axioms Factor.comm
#print axioms low_freq
#print axioms low_injective
#print axioms plane_square
#print axioms directional_resolution
#print axioms reconstruct_directions
end Helmholtz.Interfaces.RayCompactness
end
