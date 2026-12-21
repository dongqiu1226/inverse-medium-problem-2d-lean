import ChartOutput21

/-! Test the difference of the two local quantizations on a common
Euclidean packet. The chart is bounded in both directions but need
not preserve the unweighted disk norm. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ} {A : Op ℂ LocalOp}
set_option maxHeartbeats 2400000

def FlatSymbol (D : Set ℂ) (φ : C(ℂ,ℝ)) (s : Sym) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧
  SymbolSequence (fun _ => 1) (fun n => (s n).1) ∧
  SymbolSequence (fun _ => 1) (fun n => (s n).2) ∧
  ∃ K : Set PhasePt, IsCompact K ∧ (∀ x ∈ K, ∀ᶠ z in 𝓝 x.1, φ z = 1) ∧
    ∀ n x, x ∉ K → valueAt s n x = 0

theorem flat_of_supported {φ : C(ℂ,ℝ)} {s : Sym} {K : Set PhasePt}
    (h : Supported M D φ s K) : FlatSymbol D φ s := by
  obtain ⟨sm,hc,hd,hk,_,one,r,i,zero⟩ := h
  exact ⟨sm,hc,hd,r,i,K,hk,one,zero⟩

def EuclideanPackets (A : Op ℂ LocalOp) :=
  ∀ U : Set ℂ, IsOpen U → U ⊆ Metric.ball (0:ℂ) 4 →
  ∀ h : ℕ → ℝ, (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
  ∀ (φ ψ : C(ℂ,ℝ)) (s t : Sym), FlatSymbol U φ s → FlatSymbol U ψ t →
  ∀ x : PhasePt, x.1 ∈ U → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∃ u : Waves area, ‖u‖ = 1 ∧ (∀ᵐ z ∂area, coordinates z ∉ U → u z = 0) ∧
      ‖(disk A h φ s n - disk A h ψ t n) u - (valueAt s n x - valueAt t n x) • u‖ ≤ δ

theorem packet_transfer (p : Transfer ν M a D f) (ht : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (test : EuclideanPackets A) :
    PacketBound A p k := by
  intro φ ψ s t K L hs ht' x hx ε he
  have hd : D ⊆ Metric.ball (0:ℂ) 4 :=
    p.small.trans (Metric.closedBall_subset_ball (by norm_num))
  let c := ‖p.lift‖ + 1
  let d := ‖p.read‖ + 1
  have hc : 0 < c := by unfold c; positivity
  have hd' : 0 < d := by unfold d; positivity
  filter_upwards [test D p.round.region hd (scale k) ht hz φ ψ s t (flat_of_supported hs)
    (flat_of_supported ht') x hx.1 (ε / d / c) (by positivity)] with n hn
  obtain ⟨u,hu,hu',herr⟩ := hn
  let v := p.lift u
  have hv : p.read v = u := by
    apply Lp.ext
    filter_upwards [p.recovery u,p.read_ae v,hu'] with z h₁ h₂ h₃
    by_cases h : coordinates z ∈ D
    · exact h₁ h
    rw [h₂,indicator_of_notMem (show z ∉ patch D from h),h₃ h]
  have hv' : 1 ≤ d * ‖v‖ := by
    calc
      1 = ‖p.read v‖ := by rw [hv,hu]
      _ ≤ ‖p.read‖ * ‖v‖ := p.read.le_opNorm v
      _ ≤ d * ‖v‖ := by unfold d; gcongr; linarith
  have hvp : 0 < ‖v‖ := pos_of_mul_pos_right (zero_lt_one.trans_le hv') hd'.le
  let T := packed A p k φ s n - packed A p k ψ t n
  let z := valueAt s n x - valueAt t n x
  have eq : T v - z • v =
      p.lift ((disk A (scale k) φ s n - disk A (scale k) ψ t n) u - z • u) := by
    rw [map_sub,map_smul,sub_apply,sub_apply,map_sub]
    change p.lift (disk A (scale k) φ s n (p.read v)) -
      p.lift (disk A (scale k) ψ t n (p.read v)) - z • v = _
    rw [hv]
  have bound : ‖T v - z • v‖ ≤ ε * ‖v‖ := by
    rw [eq]
    refine (p.lift.le_opNorm _).trans ?_
    calc
      _ ≤ c * (ε / d / c) := mul_le_mul (by unfold c; linarith) herr (norm_nonneg _) hc.le
      _ = ε / d := mul_div_cancel₀ _ hc.ne'
      _ ≤ ε * ‖v‖ := by
        rw [div_le_iff₀ hd',mul_assoc,mul_comm ‖v‖]
        exact le_mul_of_one_le_right he.le hv'
  apply le_of_mul_le_mul_right _ hvp
  rw [add_mul,← norm_smul]
  exact (norm_le_norm_sub_add (z • v) (T v)).trans (by
    rw [norm_sub_rev,add_comm]
    exact add_le_add (T.le_opNorm _) bound)

#print axioms packet_transfer
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
