import FinishAMatrixTime

/-! §4.3. Recover the operator norm on the two disks by keeping both
test vectors arbitrary throughout the Stone subtraction. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory
open scoped Topology Real ContDiff
open Helmholtz.HourD (Operators)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.P1S4Resolvent (resolves resolvent)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ} {J : Set ℝ}
    {h a b S T A d k₀ M F K : ℝ}
set_option maxHeartbeats 2000000

theorem signal_charge (ha : 0 < a) (hab : a ≤ b) (hA : 0 ≤ A) (hM : 0 ≤ M)
    (hF : 0 ≤ F) (hK : 0 ≤ K) (n : ℕ) (hh : 0 < h) (W : Op) (hW : ‖W‖ ≤ F)
    {E : ℝ} (hE : E ∈ Icc (a^2) (b^2)) (f g : Signal) :
    2*(‖W f‖*(transferCost A M b (K*h^(n+3)) S * ‖W g‖)/E) ≤
    2*(F*(transferCost A M b K S * F)/a^2)*h^(n+3)*‖f‖*‖g‖ := by
  have hx (v : Signal) := (W.le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hW (norm_nonneg v))
  have hq := transfer_cost_nn hA hM (ha.trans_le hab).le
    (mul_nonneg hK (pow_nonneg hh.le (n+3))) S
  calc
    _ ≤ 2*(F*‖f‖*(transferCost A M b (K*h^(n+3)) S*(F*‖g‖))/a^2) := by
      gcongr <;> first | exact hE.1 | exact hx _
    _ = _ := by unfold transferCost; ring

theorem matrix_band (P : Physics Y G D S k₀ A d) (e : Energy χ a b) (c : Clock «ω» T)
    (X : Exit m χ «ω» S T) (hm : Smoothing m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G) (n : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      Nonempty (Weights (m h)) ∧ ∀ w : Weights (m h),
      ∀ E ∈ Icc (a^2) (b^2), ∀ f g : Signal, Inside S f → Inside S g →
        ‖(χ E:ℂ)*densityPair h (traceRow (D.V (m h) (Real.sqrt E/h)) (w.T f))
          (traceRow (D.V (m h) (Real.sqrt E/h)) (w.T g)) - fullTime m χ «ω» h E f g‖ ≤
          Z*h^(n+3)*‖f‖*‖g‖ := by
  let H := e.band c
  obtain ⟨R,hf⟩ := P.asymptotic
  obtain ⟨M,J,hM,hJ,hw⟩ := weight_uniform hm
  obtain ⟨K,hK,hr⟩ := actual_return P.classical P.divergence hf X.cone P.radius X.outside
    X.high H.pos b H.length (H.smooth.of_le (by simp)) X.late X.pure X.action X.decay
    H.profile P.lower hJ n
  have ha := e.pos
  have hd := transfer_cost_nn P.bounded.nonneg hM (ha.trans_le e.order).le hK S
  have hsml : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun s : ℝ => k₀*s) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀ * (0:ℝ) < a by simpa using ha))
  refine ⟨2*(J*(transferCost A M b K S * J)/a^2),by positivity,?_⟩
  filter_upwards [hg,hw,hr,resolves hm,hsml,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
      with h hs hv hu hj h₀ hh h₁
  have hh' : 0 < h := hh
  refine ⟨hv.2.1,fun w E hE f g h₁f h₁g => ?_⟩
  have hn (x : Plane) := P.lower.trans_le (hs.1.2.1 x)
  obtain ⟨Ω,meas,hq⟩ := realise P.spectral w hn h
  letI := meas
  obtain ⟨μ,Φ,p,_,onto,hp,hp₀,rep⟩ := hq
  obtain ⟨U,Q,ev,hQ,_⟩ := spectral_window_exists w hn onto hp hp₀ rep
    H.profile.smooth.continuous H.profile.compact H.profile.positive
  have hprop := spectral_propagator_unrestricted w hn onto hp rep ev hQ
    H.profile.smooth.continuous H.profile.compact H.profile.positive
  rw [← whole_matrix H.profile c hh' hj.2 onto hp ev hQ hprop E f g]
  have hcut := signal_jump P.classical P.lap P.cuts P.bounded P.lower hs.1 hs.2 hv.1
    H.pos H.order hh' (le_of_lt h₁) ((le_div_iff₀ hh').mpr h₀.le) P.radius w
    onto hp rep ev hQ H.profile (H.smooth.of_le (by simp)) H.unit H.length H.stop
    (by positivity) (hu hs.1 w (hv.2.2 w) onto hp rep ev hQ) E hE h₁f h₁g
  exact hcut.trans (signal_charge ha e.order P.bounded.nonneg hM hJ hK n hh' w.T
    (hv.2.2 w) hE f g)

theorem signal_tail (hm : Smoothing m) (H : Profile χ)
    (hw : ContDiff ℝ ∞ «ω») (hk : HasCompactSupport «ω»)
    (hj : IsOpen J) (hs : tsupport χ ⊆ J) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E ∉ J, ∀ f g : Signal,
      ‖fullTime m χ «ω» h E f g‖ ≤ K*h^n*(1+|E|)^(-(n:ℝ))*‖f‖*‖g‖ := by
  obtain ⟨δ,hδ,hg⟩ := margin H hj hs
  obtain ⟨C,hC,hc⟩ := response_decay H hδ hg hw hk (n+1)
  refine ⟨C/(2*π),by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,resolves hm] with h hh hJ E hE f g
  have hp : 0 < h := hh
  rw [full_response H hw.continuous hk m hJ.2 hp,norm_mul,norm_inv,
    Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ 2*π*h)]
  have hv := hc _ hJ.2 h hp E hE
  have hv' : ‖response (Helmholtz.P1S4Resolvent.resolvent (m h) h) χ «ω» h E‖ ≤ C*h^(n+1)/(1+|E|)^n :=
    hv.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_add_right n 1)))
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hv' (norm_nonneg g))) (norm_nonneg f)))
      (by positivity)).trans_eq ?_
  rw [pow_succ,Real.rpow_neg (by positivity),Real.rpow_natCast] <;> field_simp <;> ring

#print axioms matrix_band
#print axioms signal_tail
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
