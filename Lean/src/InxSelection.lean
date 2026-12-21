import InxColumns

/-!
TeX 2051–2055. Recover the selection rule before any truncation,
for the nonlinear far-field amplitude obtained from the volume
equation. The signs below use the convention that the first reported
Fourier index is minus the outgoing column index.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ComplexConjugate

namespace Helmholtz.Optimality.AngularParity.Disk.LogTail
open Helmholtz.Radial Helmholtz.Simple.CircularData

def gapSignal (F : Bool → ℝ → ℝ → ℂ) (β α : ℝ) := F false β α - F true β α

theorem response_gap {k : ℝ} {F : Bool → ℝ → ℝ → ℂ} {Q : Bool → Response State}
    (h : ∀ s, F s = measurement (Q s) (negativeWave k) (positiveWave k) (farPrefactor k)) :
    gapSignal F = measurement (Q false-Q true)
      (negativeWave k) (positiveWave k) (farPrefactor k) := by
  funext β α
  simp only [gapSignal,h,measurement,ContinuousLinearMap.sub_apply,mul_sub]

theorem entry_gap {k : ℝ} (hk : 0 < k) {F : Bool → ℝ → ℝ → ℂ}
    {Q : Bool → Response State}
    (h : ∀ s, F s = measurement (Q s) (negativeWave k) (positiveWave k) (farPrefactor k))
    (i j : ℤ) :
    fourierEntry (gapSignal F) i j =
      fourierEntry (F false) i j - fourierEntry (F true) i j := by
  rw [response_gap h,h false,h true]
  simp only [entry_modes _ (expansion_negative hk.le) (expansion_positive hk.le),
    ContinuousLinearMap.sub_apply,mul_sub]

theorem rotated_kernel {H : Profile} (d : Relations H) {N : ℕ} {k : ℝ}
    {G U : Operator State}
    (hU : ∀ w, ∀ᵐ x ∂μ, U w x = w (spin N x))
    (hG : ∀ v, ∀ᵐ x ∂μ, G v x = ∫ y, green H k ‖x-y‖ * v y ∂μ) :
    ∀ w, U (G w) = G (U w) := by
  have hfree (w : State) :
      ∀ᵐ x ∂μ, G w x = ∫ y, green H k ‖point x - point y‖ * w y ∂μ := by
    filter_upwards [hG w,domain_ae] with x hx hd
    rw [hx]
    refine integral_congr_ae ?_
    filter_upwards [domain_ae] with y hy
    rw [distance_agrees hd hy]
  have hmeas (x : Helmholtz.Concentration.Plane) :
      AEStronglyMeasurable (fun y ↦ green H k ‖point x-point y‖) μ :=
    ((green_measurable d k).comp
      (measurable_const.sub point_measurable).norm).aestronglyMeasurable
  exact rotate_green (g := fun x y ↦ green H k ‖point x-point y‖)
    (spin_preserves N) hU hfree hmeas (radial_green (spin_point N) (green H k))

theorem rotated_medium {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    {U : Operator State} {M : Bool → Operator State}
    (hU : ∀ w, ∀ᵐ x ∂μ, U w x = w (spin N x))
    (hM : ∀ s v, ∀ᵐ x ∂μ, M s v x = multiplier N a s x * v x) :
    ∀ s w, U (M s w) = M (!s) (U w) := by
  let q := fun z ↦ mode N (radialFactor a) (point z)
  have hq : ∀ᵐ z ∂μ, q (spin N z) = -q z := by
    filter_upwards with z
    unfold q
    rw [spin_point,mode_rotation hN]
  have hmul (s : Bool) (w : State) :
      ∀ᵐ x ∂μ, M s w x = signedValue q s x * w x := by
    filter_upwards [hM s w,domain_ae] with x hx hd
    rw [hx,multiplier_agrees N a s hd]
  exact rotate_contrast hq (spin_preserves N) hU hmul

theorem column_shift {N : ℕ} {k : ℝ} (hk : 0 < k)
    {U : Operator State} (hU : ∀ w, ∀ᵐ x ∂μ, U w x = w (spin N x)) :
    ∀ j, U (column (positiveWave k) j) = rootPhase N j • column (positiveWave k) j := by
  have hp := planeWave_integrable (μ := μ) point_measurable radius hk.le
  have hi := incident_column point_measurable k hp
    (Eventually.of_forall (fun t ↦ planeWave_value point_measurable k t))
  exact rotate_incident (spin_preserves N) (Eventually.of_forall (spin_point N)) hU hi

theorem amplitude_formula {k : ℝ} {M D : Bool → Operator State}
    {F : Bool → ℝ → ℝ → ℂ}
    (h : ∀ s, F s = measurement (diskResponse k ((M s).comp (D s)))
      (negativeWave k) (positiveWave k) (farPrefactor k)) (s : Bool) :
    F s = angularKernel (farConstant k) (positiveWave k) M
      (fun t ↦ D t ∘ positiveWave k) s := by
  rw [h s]
  funext β α
  change farPrefactor k * ((k:ℂ)^2 *
    inner ℂ (conjugateState (negativeWave k β)) (M s (D s (positiveWave k α)))) = _
  rw [negativeWave,conjugate_involution,angularKernel,far_factor,mul_assoc] <;> rfl

theorem parity_rule {H : Profile} (d : Relations H) (h : Nicholson H)
    (hLimit : Tendsto (normalizedRadial H) atTop (𝓝 hankelLead))
    {B : ℝ} (hB : 0 ≤ B) {N : ℕ} (hN : 1 ≤ N) (hlarge : (2*freeC*B)^2 ≤ N)
    {m b k : ℝ} (hm : 2 ≤ m) (hb : |b| ≤ B) (hk : 0 < k) (hK : k ≤ 2*N/Real.exp 1)
    {F : Bool → ℝ → ℝ → ℂ} (hF : measured H k N (b/(N:ℝ)^m) F)
    (i j : ℤ) (hn : fourierEntry (gapSignal F) (-i) j ≠ 0) :
    ∃ w : ℤ, i+j = (2*w+1)*(N:ℤ) := by
  obtain ⟨G,M,D,hG,hM,hD,hu,hQ⟩ := shared_operators d h hLimit hB hN hlarge hm hb hk hK hF
  obtain ⟨U,hU⟩ := rotation_operator N
  let u := fun t ↦ D t ∘ positiveWave k
  have h₀ := fun s ↦ (hQ s).2
  have h₁ : Integrable (positiveWave k) arc :=
    planeWave_integrable (μ := μ) point_measurable radius hk.le
  have h₂ (s : Bool) : Integrable (u s) arc := (D s).integrable_comp h₁
  have h₃ : Equation G (column (positiveWave k)) M (fun s ↦ column (u s)) :=
    column_equation h₁ h₂ (fun s ↦ Eventually.of_forall fun t ↦ hD s (positiveWave k t))
  have h₄ := measured_eq (farConstant k) h₁ M h₂
  have hne : difference (normalized (farConstant k)) (column (positiveWave k)) M
      (fun s ↦ column (u s)) (-i) j ≠ 0 := by
    rw [← h₄,measuredDifference,same_entry,same_entry]
    rw [entry_gap hk h₀,amplitude_formula h₀ false,amplitude_formula h₀ true] at hn
    exact hn
  obtain ⟨⟨r,hr⟩,_⟩ := full_parity hN h₃ hu (rotate_unitary (spin_preserves N) hU)
    (rotated_kernel d hU hG) (rotated_medium hN hU hM)
    (column_shift hk hU) _ (-i) j hne
  exact ⟨-r-1,by linear_combination -hr⟩

theorem total_order {N : ℕ} {i j w : ℤ} (h : i+j = (2*w+1)*(N:ℤ)) :
    N ≤ i.natAbs+j.natAbs := by
  have hp : (0:ℤ) ≤ N := by omega
  by_cases hw : 0 ≤ w
  · have hh : (N:ℤ) ≤ i+j := by rw [h]; nlinarith
    omega
  · have hh : i+j ≤ -(N:ℤ) := by
      have ht : w ≤ -1 := by omega
      rw [h]
      nlinarith
    omega

#print axioms response_gap
#print axioms entry_gap
#print axioms rotated_kernel
#print axioms rotated_medium
#print axioms column_shift
#print axioms amplitude_formula
#print axioms parity_rule
#print axioms total_order

end Helmholtz.Optimality.AngularParity.Disk.LogTail
end
