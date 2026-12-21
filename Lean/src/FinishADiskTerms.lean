import FinishADiskForms

/-! Exact normalization and the two compactly localized kernels.
The synthesis map already contains one angular factor (2π)⁻¹. -/
noncomputable section
namespace Helmholtz.Main.Evaluation
open MeasureTheory Set Filter ContinuousLinearMap
open scoped Topology ContDiff InnerProduct Real ComplexConjugate
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (State Op Pair Represents timeIntegral)
open Helmholtz.P1S4Local (cutoff truncate cutoff_mult cutoff_zero)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.HourD (Operators)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Direct.Cut (Synthesis)
open Helmholtz.Paper.SmoothRows (gram)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.FirstWave.CommonDisk (mem_ball)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2200000

variable {D : Operators} {m : ℝ → Plane → ℝ} {χ η «ω» : ℝ → ℝ} {R h E S : ℝ}

def densityMap (h : ℝ) : CircleL2 →L[ℂ] CircleL2 :=
  ((2*h^2:ℝ):ℂ)⁻¹ • ContinuousLinearMap.id ℂ CircleL2

def localDensity (D : Operators) (R : ℝ) (m : ℝ → Plane → ℝ) (h E : ℝ) :=
  matrix (channel D R h E (m h)) (densityMap h)

def evolution (R : ℝ) (m : ℝ → Plane → ℝ) (η χ : ℝ → ℝ) (h t : ℝ) :=
  matrix (source m η R h) (P1S4Resolvent.operator m χ h t)

def transformed (m : ℝ → Plane → ℝ) (χ «ω» : ℝ → ℝ) (h E : ℝ) :=
  ((2*π*h:ℝ):ℂ)⁻¹ • response (P1S4Resolvent.resolvent (m h) h) χ «ω» h E

def difference (D : Operators) (R : ℝ) (m : ℝ → Plane → ℝ) (η χ «ω» : ℝ → ℝ)
    (h E : ℝ) :=
  matrix (channel D R h E (m h)) ((χ E:ℂ) • densityMap h) -
    matrix (source m η R h) (transformed m χ «ω» h E)

def residual (D : Operators) (R : ℝ) (m : ℝ → Plane → ℝ) (η χ «ω» : ℝ → ℝ)
    (h E : ℝ) : Op :=
  let V := channel D R h E (m h)
  let F := source m η R h
  V ∘L ((χ E:ℂ) • densityMap h) ∘L V† - F ∘L transformed m χ «ω» h E ∘L F†

theorem evolution_eq (m : ℝ → Plane → ℝ) (H : Profile χ) (G : Profile η)
    (he : ∀ s ∈ tsupport χ, η s = 1) (R h t : ℝ) :
    let F := source m η R h
    let β := truncate 0 R
    F ∘L P1S4Resolvent.operator m χ h t ∘L F† =
      β ∘L P1S4Resolvent.operator m χ h t ∘L β† := by
  have hi (h t : ℝ) : source m η R h * P1S4Resolvent.operator m χ h t =
      truncate 0 R * P1S4Resolvent.operator m χ h t := by
    unfold source P1S4Resolvent.operator
    rw [mul_assoc,WFA0.band H G he]
  exact congrFun (congrFun (WFA0.replace_both hi hi) h) t

theorem evolution_sample (hh : 0 < h) (F : Op) (m : ℝ → Plane → ℝ)
    (χ «ω» : ℝ → ℝ) (E : ℝ) (p : Helmholtz.Interfaces.Pair) :
    timeIntegral «ω» (fun h t => matrix F (P1S4Resolvent.operator m χ h t)) h E p =
      fullTime m χ «ω» h E (evaluation F p.1) (evaluation F p.2) := by
  rw [timeIntegral,TwoTimes.sample_formula hh,fullTime,timeKernel]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [← mul_assoc]
  rfl

theorem difference_eq (hh : 0 < h) (H : Profile χ) (hw : Continuous «ω»)
    (hk : HasCompactSupport «ω») (hj : IsSelfAdjoint (P1S4Resolvent.resolvent (m h) h))
    (D : Operators) (R E : ℝ) (η : ℝ → ℝ) :
    difference D R m η χ «ω» h E =
      (fun p => (χ E:ℂ)*localDensity D R m h E p) -
       timeIntegral «ω» (evolution R m η χ) h E := by
  ext p : 1
  have hi : timeIntegral «ω» (evolution R m η χ) h E p =
      fullTime m χ «ω» h E (evaluation (source m η R h) p.1)
        (evaluation (source m η R h) p.2) :=
    evolution_sample hh (source m η R h) m χ «ω» E p
  rw [difference,Pi.sub_apply,Pi.sub_apply,hi,full_response H hw hk m hj hh]
  simp only [matrix,localDensity,transformed,smul_apply,inner_smul_right]

theorem root_adjoint {q : Plane → ℝ} (w : Weights q) : w.T† = w.T := by
  ext f : 1
  apply ext_inner_right ℂ
  intro g
  rw [adjoint_inner_left,spatial_symmetric w.root]

theorem test_inside (hr : 0 < R) (hs : 2*R < S) (f : State) :
    Inside S ((adjoint (truncate 0 R)) f) := by
  rw [(cutoff_mult hr 0).selfAdjoint]
  filter_upwards [cutoff_mult hr 0 f] with x hx hn
  have hle := le_of_not_gt (mt mem_ball.mpr hn)
  rw [hx,cutoff_zero hr (by rw [dist_zero_right]; exact hs.le.trans hle),
    Complex.ofReal_zero,zero_mul]

theorem spectrum_test {q : Plane → ℝ} (w : Weights q) (V : Synthesis)
    (R h : ℝ) (c : ℂ) (f g : State) :
    let Z := survey R w V
    inner ℂ f ((Z ∘L (c • densityMap h) ∘L Z†) g) =
      c*densityPair h (traceRow V (w.T ((adjoint (truncate 0 R)) f)))
        (traceRow V (w.T ((adjoint (truncate 0 R)) g))) := by
  dsimp only
  rw [comp_apply,← adjoint_inner_left (survey R w V)]
  simp only [comp_apply,survey,adjoint_comp,
    root_adjoint,smul_apply,densityMap,id_apply,inner_smul_right,densityPair,
    gram,traceRow,inner_smul_left,Complex.conj_ofReal]
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  by_cases hh : h = 0
  · simp [hh]
  have hn := Complex.ofReal_ne_zero.mpr hh
  push_cast
  field_simp
  <;> ring

#print axioms difference_eq
#print axioms spectrum_test
end Helmholtz.Main.Evaluation
end
