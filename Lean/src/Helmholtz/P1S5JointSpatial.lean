import Helmholtz.P1S5SpatialGraph

/-!
Class C. Lemma 5.9, source/main.tex 3082–3112.
A spatial derivative in the uniform circle norm and an ordinary
angular derivative yield a joint real Fréchet derivative. Only the
two coordinate values of the spatial derivative must be controlled.
-/
noncomputable section
namespace Helmholtz.P1S5Flow
open Helmholtz.P1S5Angular Helmholtz.Concentration Real Filter Set
open scoped Topology ComplexConjugate
local instance : Fact (0 < 2*π) := ⟨period_pos⟩
set_option maxHeartbeats 1450000


abbrev JointPoint := Plane × ℝ
abbrev JointMap := JointPoint →L[ℝ] ℂ

def axisMap (i : Fin 2) : ℂ →L[ℝ] JointMap :=
  ContinuousLinearMap.smulRightL ℝ JointPoint ℂ
    ((EuclideanSpace.proj i).comp (ContinuousLinearMap.fst ℝ Plane ℝ))

def turnMap : ℂ →L[ℝ] JointMap :=
  ContinuousLinearMap.smulRightL ℝ JointPoint ℂ (ContinuousLinearMap.snd ℝ Plane ℝ)

def jointD (f g : Field) (p : JointPoint) : JointMap :=
  axisMap 0 (Dx p.1 (basisVec 0) f p.2) + axisMap 1 (Dx p.1 (basisVec 1) f p.2) +
    turnMap (g p.1 p.2)

theorem coord_decomp (v : Plane) : v = v 0 • basisVec 0 + v 1 • basisVec 1 := by
  ext i
  fin_cases i <;> simp [basisVec]

theorem joint_coeff (A : Plane →L[ℝ] Wave) (v : Plane) (t : ℝ) :
    asReal (A v) t = v 0 • asReal (A (basisVec 0)) t + v 1 • asReal (A (basisVec 1)) t := by
  conv_lhs => rw [coord_decomp v,map_add,map_smul,map_smul]
  rfl

theorem joint_varies (A : Plane →L[ℝ] Wave) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ v : Plane, ‖asReal (A v) s - asReal (A v) t‖ ≤ ε * ‖v‖ := by
  have h (i : Fin 2) : ∀ᶠ s in 𝓝 t,
      ‖asReal (A (basisVec i)) s - asReal (A (basisVec i)) t‖ < ε/2 := by
    have hc := ((asReal_continuous (A (basisVec i))).sub
      (continuous_const (y:=asReal (A (basisVec i)) t))).norm
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using half_pos hε))
  filter_upwards [h 0,h 1] with s hs₀ hs₁
  intro v
  rw [joint_coeff A v s,joint_coeff A v t,add_sub_add_comm,← smul_sub,← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact (add_le_add
    (mul_le_mul (PiLp.norm_apply_le v 0) hs₀.le (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul (PiLp.norm_apply_le v 1) hs₁.le (norm_nonneg _) (norm_nonneg _))).trans_eq
      (by ring)

theorem joint_spatial {f g : Field} {z : Plane} {t : ℝ}
    (hf : Spatial z f) (hg : HasDerivAt (f z) (g z t) t) :
    HasFDerivAt (fun p : JointPoint => f p.1 p.2) (jointD f g (z,t)) (z,t) := by
  obtain ⟨F,hF,he⟩ := hf
  let A := fderiv ℝ F z
  have ha : HasFDerivAt F A z := hF.hasFDerivAt
  have hb := hg.hasFDerivAt
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff] at ha hb ⊢
  intro ε hε
  have hp : 0 < ε/3 := by positivity
  have h₁ : Tendsto Prod.fst (𝓝 (z,t)) (𝓝 z) := continuous_fst.continuousAt
  have h₂ : Tendsto Prod.snd (𝓝 (z,t)) (𝓝 t) := continuous_snd.continuousAt
  filter_upwards [h₁.eventually (ha hp),h₂.eventually (hb hp),h₁.eventually he,
    h₂.eventually (joint_varies A t hp)] with p hx hy he' hs
  let v := p.1-z
  have h₀ : ‖f p.1 p.2 - f z p.2 - asReal (A v) p.2‖ ≤ ε/3 * ‖v‖ := by
    rw [← he',← he.self_of_nhds]
    exact ((F p.1-F z-A v).norm_coe_le_norm _).trans hx
  have hv : ‖v‖ ≤ ‖p-(z,t)‖ := le_max_left _ _
  have hw : ‖p.2-t‖ ≤ ‖p-(z,t)‖ := le_max_right _ _
  have hy' : ‖f z p.2 - f z t - (p.2-t) • g z t‖ ≤ ε/3 * ‖p.2-t‖ := hy
  have hj : jointD f g (z,t) (p-(z,t)) = asReal (A v) t + (p.2-t) • g z t := by
    change v 0 • Dx z (basisVec 0) f t + v 1 • Dx z (basisVec 1) f t + _ = _
    rw [wave_derivative hF he,wave_derivative hF he,joint_coeff A v t]
    rfl
  rw [hj,show f p.1 p.2 - f z t - (asReal (A v) t + (p.2-t) • g z t) =
    (f p.1 p.2 - f z p.2 - asReal (A v) p.2) + (asReal (A v) p.2 - asReal (A v) t) +
    (f z p.2 - f z t - (p.2-t) • g z t) by abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add h₀ (hs v))) hy').trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hv hp.le,mul_le_mul_of_nonneg_left hw hp.le]

#print axioms coord_decomp
#print axioms joint_coeff
#print axioms joint_varies
#print axioms joint_spatial
end Helmholtz.P1S5Flow
end
