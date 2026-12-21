import WFC1Slab
import WFC1Correction

/-! TeX 2345–2388. The spatial operators in the mode recursion are
the two physical modulations of the same disk amplitude. At readout
the exact off-axis remainder has no zero mode at odd order. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Visits
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
variable (M : Model ℂ) (N k : ℝ) (F : DiskOp)

def harmonicValue : C(Disk,ℂ) :=
  ⟨fun z => ((envelope M (coordinates z) : ℂ) *
    Complex.exp (((N * M.ℓ (coordinates z) : ℝ) : ℂ) * Complex.I))/2,by fun_prop⟩

def harmonic : P1Off.Op (Waves area) :=
  ((pointwise area (harmonicValue M N)).restrictScalars ℝ).toLinearMap

theorem harmonics (u : Waves area) :
    pert M N u = harmonic M N u + harmonic M (-N) u := by
  have he : waveValue coordinates M N = harmonicValue M N + harmonicValue M (-N) := by
    apply ContinuousMap.ext
    intro z
    simp only [waveValue,harmonicValue,envelope,Q,ripple,ContinuousMap.coe_mk,
      ContinuousMap.add_apply,Complex.ofReal_mul,Complex.ofReal_cos,Complex.cos,Complex.ofReal_neg]
    ring
  change pointwise area (waveValue coordinates M N) u =
    pointwise area (harmonicValue M N) u + pointwise area (harmonicValue M (-N)) u
  rw [he]
  apply Lp.ext
  filter_upwards [pointwise_ae area (harmonicValue M N + harmonicValue M (-N)) u,
    Lp.coeFn_add (pointwise area (harmonicValue M N) u) (pointwise area (harmonicValue M (-N)) u),
    pointwise_ae area (harmonicValue M N) u,pointwise_ae area (harmonicValue M (-N)) u]
    with z hz ha hp hm
  rw [hz,ha,Pi.add_apply,hp,hm,ContinuousMap.add_apply,add_mul]

open P1Off in
set_option maxHeartbeats 1600000 in
theorem off_mode_bound (x : Angle) (u : Waves area) (n : ℕ) (ho : (n+1)%2=1)
    (P : P1Off.Op (Waves area))
    (solve : ℤ → P1Off.Op (Waves area) → P1Off.Op (Waves area))
    {K ε η : ℝ} (hK : 1 ≤ K) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (hs : ∀ a, solve a 0 = 0) :
    let G := (R M F).restrictScalars ℝ
    let Q := pert M N
    let C := probeAt M k F x
    let p := harmonic M N
    let q := harmonic M (-N)
    let L := effective p q solve
    ‖G‖ ≤ K → ‖G.comp Q‖ ≤ K → ‖C‖ ≤ K → ‖C.comp Q‖ ≤ K →
    (∀ j ≤ n, P (G (source G L u j)) = source G L u j) →
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ‖solve a (rhs p q solve j a) (P u)‖ ≤ η) →
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ v,
      G (P (solve a (rhs p q solve j a) v)) = solve a (rhs p q solve j a) v) →
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ v, C (P (solve a (rhs p q solve j a) v)) = 0) →
    (∀ j ≤ n, ∀ i ≤ j, ∀ a ∈ band (i+1), a ≠ 0 →
      ‖modal_error P p q solve i a (series G L u (j-i))‖ ≤ ε) →
    ‖readTerm M N k F n x u‖ ≤ ((n:ℝ)+1)*K^(n+1)*
      (((n:ℝ)+1)*((2*(n:ℝ)+3)*ε) + (2*(n:ℝ)+3)*η) := by
  intro G Q C p q L h₁ h₂ h₃ h₄ hG hcut hout hgreen hlocal
  exact mode_bound P G Q p q solve u C hK hε hη hs (harmonics M N)
    h₁ h₂ h₃ h₄ n ho hG hcut hout hgreen hlocal

#print axioms harmonics
#print axioms off_mode_bound
end Helmholtz.Instability.P1HS.Cone.WFC1
