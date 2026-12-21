import FinishCrossAnnulusCaps

/-! §4.8 (C). Read the two actual angular traces at the endpoints.
Only the input is multiplied by the plateau.  The outgoing row
remains the compactly measured row at every point. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late.LongJets
open Set Filter MeasureTheory ContinuousLinearMap Causal
open scoped Topology ContDiff Real InnerProduct ComplexConjugate Classical
open Helmholtz.Data (Plane)
open Helmholtz.Interfaces (Pair State)
open Helmholtz.P1S4Actual (Pure fixedRow)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Main.Evaluation
open Helmholtz.P1S4Local (cutoff truncate cutoff_one cutoff_zero cutoff_mult bump)
open Helmholtz.HourD (Operators positive_rows)
open Helmholtz.HourD.Flight (ClassAt)
open Helmholtz.Radial.Circle (CircleL2)
open Helmholtz.Paper.SmoothRows (gram weighted angular_pairing evalRow)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 768
set_option maxHeartbeats 2800000

variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators} {U : ClassAt}
    {m n : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ} {l : Plane → ℝ}
    {a b S T A d k₀ h E L : ℝ} {B : Symbol} {v : Plane → ℝ} {j : ℕ}

private theorem channel_value (P : Physics Y G D S k₀ A d) (hs : 5 ≤ S)
    (hv : v ∈ G) (hc : Continuous v) (hw : Nonempty (Weights v))
    (hk : 0 < Real.sqrt E/h) (hy : Budget (channel D 2 h E v) j h L)
    (y : Plane) (hy' : ‖y‖ ≤ 2) :
    arrivals h v (D.r v) E y = ((2*π:ℝ):ℂ) • evaluation (channel D 2 h E v) y := by
  let k := Real.sqrt E/h
  let V := D.V v k
  let u := D.U v k
  let w := Classical.choice hw
  have hr := (by norm_num : (0:ℝ) < 2)
  have he : channel D 2 h E v = survey 2 w V := by rw [channel,dif_pos hw]
  apply ext_inner_right ℂ
  intro g
  have hval : ⇑(channel D 2 h E v g) =ᵐ[volume]
      restrictedField 2 v (Direct.Cut.synthesisValue u g) := by
    rw [he]
    filter_upwards [cutoff_mult hr 0 (w.T (V g)),w.root (V g),P.cuts.cut _ hv k hk g]
      with x hx hx' hx''
    change truncate 0 2 (w.T (V g)) x = _
    rw [hx,hx',hx'']
    by_cases hi : x ∈ ball S
    · rw [indicator_of_mem hi]
      rfl
    have ho : S ≤ ‖x‖ := le_of_not_gt (mt mem_ball.mpr hi)
    simp [restrictedField,cutoff_zero hr (x:=0) (z:=x) (by rw [dist_zero_right]; linarith)]
  have hβ : Continuous (cutoff 0 2) := by
    rw [cutoff,dif_pos hr]
    exact (Helmholtz.P1S4Local.bump hr 0).continuous
  have hu : Continuous (Direct.Cut.synthesisValue u g) := (P.cuts.total _ hv k hk g).1
  have hval' := Measure.eq_of_ae_eq ((hy.2.1 g).symm.trans hval)
    (hy.1.continuous.inner (𝕜:=ℂ) continuous_const)
    ((Complex.continuous_ofReal.comp hβ).mul ((Complex.continuous_ofReal.comp hc.sqrt).mul hu))
  have eq : inner ℂ (evaluation (channel D 2 h E v) y) g =
      (cutoff 0 2 y:ℂ)*((Real.sqrt (v y):ℂ)*Direct.Cut.synthesisValue u g y) :=
    congrFun hval' y
  have hpair : Direct.Cut.synthesisValue u g y = evalRow (D.r v k y) g :=
    angular_pairing (P.cuts.angular _ hv k hk y) g
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [inner_smul_left,Complex.conj_ofReal,eq,
    cutoff_one hr (by rwa [dist_zero_right]),hpair,evalRow,arrivals,weighted,
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal]
  unfold k
  push_cast
  field_simp <;> ring

/-- The outgoing restriction can be moved to the synthesis vector, which
is already supported on the observation disk. -/
private theorem observed_value (P : Physics Y G D S k₀ A d) (hv : v ∈ G)
    (w : Weights v) (hk : 0 < Real.sqrt E/h) (B : Symbol) (x : Plane) (g : CircleL2) :
    inner ℂ (observed w h (D.V v) S B E x) g =
      ((2*π:ℝ):ℂ)*inner ℂ (fixedRow B h x) (w.T (D.V v (Real.sqrt E/h) g)) := by
  rw [observed,traceRow,inner_smul_left,Complex.conj_ofReal,adjoint_inner_left,
    ← adjoint_inner_right w.T,root_adjoint]
  congr 1
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  let k := Real.sqrt E/h
  let V := D.V v k
  filter_upwards [restrictDisk_ae S (fixedRow B h x),w.root (V g),P.cuts.cut _ hv k hk g]
    with y hr hw hu
  change inner ℂ (compactRow S B h x y) (w.T (V g) y) =
    inner ℂ (fixedRow B h x y) (w.T (V g) y)
  rw [compactRow,hr,hw,hu]
  by_cases hy : y ∈ ball S
  · rw [indicator_of_mem hy]
  simp [indicator_of_notMem hy]

def oneDensity (D : Operators) (S h : ℝ) (χ : ℝ → ℝ) (l : Plane → ℝ) (B : Symbol)
    {v : Plane → ℝ} (w : Weights v) (E : ℝ) (p : Helmholtz.Interfaces.Pair) :=
  (χ E:ℂ)*densityPair h (observed w h (D.V v) S B E p.1)
    (maskRow h (fun _ _ => 1) (planeMask l) v (D.r v) E p.2)

private theorem density_eq (P : Physics Y G D S k₀ A d) (hs : 5 ≤ S)
    (hv : v ∈ G) (hc : Continuous v) (w : Weights v)
    (hk : 0 < Real.sqrt E/h) (hh : 0 < h) (hy : Budget (channel D 2 h E v) j h L)
    (hl : plateau l (21/16) (23/16)) (B : Symbol) (χ : ℝ → ℝ) :
    oneDensity D S h χ l B w E =
      fun p => maskInput l p * mixed B h
        (w.T.comp ((D.V v (Real.sqrt E/h)).comp ((χ E:ℂ) • densityMap h)))
        (channel D 2 h E v) p := by
  funext p
  rw [oneDensity,Early.masked_density,maskInput]
  by_cases ho : 2 < ‖p.2‖
  · rw [mask_zero hl _ ho.le,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [factor,channel_value P hs hv hc ⟨w⟩ hk hy _ (le_of_not_gt ho),densityPair,gram,
      inner_smul_right,observed_value P hv w hk]
  simp only [mixed,comp_apply,densityMap,smul_apply,id_apply,map_smul,inner_smul_right]
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hn := Complex.ofReal_ne_zero.mpr hh.ne'
  push_cast
  field_simp <;> ring

theorem density_jets (q : Homogeneous) (P : Physics Y G D S k₀ A d) (hs : 5 ≤ S)
    (H : TimeGap.Band χ «ω» a b T) (M : MediumAt G U m d) (hb : Pure B)
    (hl : plateau l (21/16) (23/16)) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (w : Weights (m h)) E,
      E ∈ Icc (a^2) (b^2) →
        Cap j (C*(h^(j+4))⁻¹) (oneDensity D S h χ l B w E) := by
  have ha := H.pos
  have hA := P.bounded.nonneg
  obtain ⟨X,hX,hx⟩ := output_budget hb j
  obtain ⟨Y',hY,hy⟩ := channel_budget q P (show (0:ℝ)<2 by norm_num) (by linarith)
    M.motion.smooth (M.admitted.mono fun _ hm => hm.2) ha H.order j
  obtain ⟨_,J,_,hJ,hw⟩ := weight_uniform M.motion.smooth
  obtain ⟨F,hF,hf⟩ := density_size H.profile
  obtain ⟨Z,hZ,hz⟩ := mask_cap hl j
  let V := A/Real.sqrt a + 1
  have hv : 0 < V := by unfold V; positivity
  let C := 2^j*(Z*((J+1)*(V*F)*(2^j*(X*Y'))))
  have hd : ∀ᶠ h in 𝓝[>] (0:ℝ), k₀*h < a :=
    (show Continuous (fun t : ℝ => k₀*t) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (show k₀ * (0:ℝ) < a by simpa using ha))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hx,hy,hw,M.admitted,small_schur,hd] with h hu hu' hw' hm hsmall hk w E he
  have hp := hsmall.1
  have hr := wave_range ha hp H.order he
  have hka : a ≤ Real.sqrt E/h := ((le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right ha.le hsmall.2.1)).trans hr.1
  have hk' := ha.trans_le hka
  have hk₀ := ((le_div_iff₀ hp).mpr hk.le).trans hr.1
  have hv' : ‖D.V (m h) (Real.sqrt E/h)‖ ≤ V :=
    (P.bounded.synthesis _ hm.2 _ hk₀).trans ((div_le_div_of_nonneg_left hA
      (by positivity) (Real.sqrt_le_sqrt hka)).trans (le_add_of_nonneg_right zero_le_one))
  have hY' := hu' E he
  rw [density_eq P hs hm.2 hm.1.1.continuous w hk' hp hY' hl]
  have hc : ‖w.T.comp ((D.V (m h) (Real.sqrt E/h)).comp ((χ E:ℂ) • densityMap h))‖ ≤
      (J+1)*(V*(F*(h^2)⁻¹)) :=
    (opNorm_comp_le _ _).trans (mul_le_mul
      ((hw'.2.2 w).trans (le_add_of_nonneg_right zero_le_one))
      ((opNorm_comp_le _ _).trans
        (mul_le_mul hv' (hf h hp E) (norm_nonneg _) hv.le))
      (norm_nonneg _) (by positivity))
  have cap := hz.mul (mixed_cap hp hsmall.2.1 hb hX hY hu hY' hc)
  convert cap using 1
  unfold C
  rw [show j+4 = (j+2)+2 by omega,pow_add h (j+2)]
  ring

#print axioms density_jets
end Helmholtz.Nontrapping.ShellGain.Late.LongJets
end
