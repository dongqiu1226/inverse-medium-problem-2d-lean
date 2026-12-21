import Helmholtz.P1Band

/-! Lemma 4.7, lines 1111–1126, C. The normalized angular kernel
in MeasuredFamily and the column space of P1Band have the same mass.
Integration in energy is taken on the finite physical interval. -/
noncomputable section
open MeasureTheory Helmholtz.Scattering Helmholtz.Scattering.MeasuredFamily
open Helmholtz.P1Band Helmholtz.P1Transpose
namespace Helmholtz.P1Raw

variable {ι : Type*} [Countable ι]

theorem kernel_mass {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    (F : X × Y → ℂ) (hF : MemLp F 2 (μ.prod ν))
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (z : ι → Lp ℂ 2 μ)
    (hz : ∀ i, ∀ᵐ x ∂μ, z i x = ∫ y, b i y * F (x,y) ∂ν) :
    HasSum (fun i => ‖z i‖^2) (∫ p, ‖F p‖^2 ∂μ.prod ν) := by
  let G := fun i x => ‖z i x‖ ^ 2
  let A := fun x => ∫ y, ‖F (x,y)‖^2 ∂ν
  have hI : Integrable (fun p => ‖F p‖^2) (μ.prod ν) := hF.norm.integrable_sq
  have hL : ∀ᵐ x ∂μ, HasSum (fun i => G i x) (A x) := by
    have hz' := ae_all_iff.mpr hz
    filter_upwards [hz', hF.aestronglyMeasurable.prodMk_left,
      ((integrable_prod_iff hI.aestronglyMeasurable).mp hI).1] with x hx hm hi
    have h : MemLp (fun y => F (x,y)) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hm).mpr hi
    let v := h.toLp (fun y => F (x,y))
    have hv : ⇑v =ᵐ[ν] fun y => F (x,y) := h.coeFn_toLp
    have hpoint (i : ι) : z i x = inner ℂ (star (b i)) v := by
      rw [hx,star_pair]
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [hy]
    have hn : A x = ‖v‖^2 := by
      rw [← row_energy v]
      apply integral_congr_ae
      filter_upwards [hv] with y hy
      rw [hy]
    unfold G
    simp_rw [hpoint,hn]
    exact star_sum b v
  have hm (i : ι) : Integrable (G i) μ := (Lp.memLp (z i)).norm.integrable_sq
  have ha : Integrable (fun x => ∑' i, G i x) μ :=
    hI.integral_prod_left.congr (hL.mono fun _ h => h.tsum_eq.symm)
  have H := hasSum_integral_of_dominated_convergence (F:=G) G
    (fun i => (hm i).aestronglyMeasurable)
    (fun i => Filter.Eventually.of_forall fun x => (Real.norm_of_nonneg (sq_nonneg _)).le)
    (hL.mono fun _ h => h.summable) ha hL
  rw [integral_prod _ hI]
  simpa only [G,A,row_energy] using H

def angle : Measure ℝ := volume.restrict (Set.Ico 0 (2 * Real.pi))

theorem square : angle.prod angle = angularSquare := by
  unfold angle angularSquare
  rw [Measure.prod_restrict]
  rfl

theorem scaled {X : Type*} [MeasurableSpace X] {σ : Measure X} [SFinite σ]
    (F : X × X → ℂ) (hF : MemLp F 2 (σ.prod σ))
    (b : HilbertBasis ι ℂ (Lp ℂ 2 σ))
    (z : Columns ι (Lp ℂ 2 σ)) {c : ℝ} (hc : 0 < c)
    (hz : ∀ i, ∀ᵐ x ∂σ, (c:ℂ) * z i x = ∫ y, b i y * F (x,y) ∂σ) :
    c^2 * ‖z‖^2 = ∫ p, ‖F p‖^2 ∂σ.prod σ := by
  let w := fun i => (c:ℂ) • z i
  have hw (i : ι) : ∀ᵐ x ∂σ, w i x = ∫ y, b i y * F (x,y) ∂σ := by
    filter_upwards [Lp.coeFn_smul (c:ℂ) (z i),hz i] with x hx hy
    unfold w
    rw [hx]
    exact hy
  have hs := kernel_mass F hF b w hw
  have hnorm (i : ι) : ‖w i‖^2 = c^2 * ‖z i‖^2 := by
    unfold w
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le,mul_pow]
  simp_rw [hnorm] at hs
  exact ((columns z).mul_left (c^2)).unique hs

theorem normalized (F : Kernel) (b : HilbertBasis ι ℂ (Lp ℂ 2 angle))
    (z : Columns ι (Lp ℂ 2 angle))
    (hz : ∀ i, ∀ᵐ x ∂angle, ((2*Real.pi:ℝ):ℂ) * z i x = ∫ y, b i y * F (x,y) ∂angle) :
    ‖z‖^2 = (‖F‖/(2*Real.pi))^2 := by
  let : SFinite angle := by unfold angle; infer_instance
  have hF : MemLp (⇑F) 2 (angle.prod angle) := by rw [square]; exact Lp.memLp F
  rw [div_pow,eq_div_iff (by positivity),mul_comm]
  refine (scaled (σ:=angle) (⇑F) hF b z (c:=2*Real.pi) (by positivity) hz).trans ?_
  rw [square]
  exact row_energy F

#print axioms scaled
variable {M Λ : Type*}
def band (o : Fields M Λ) : Measure ℝ := volume.restrict (Set.Icc (o.a^2) (o.b^2))
abbrev Range (ι : Type*) (o : Fields M Λ) :=
  Lp (Columns ι (Lp ℂ 2 angle)) 2 (band o)

set_option maxHeartbeats 650000 in
theorem energy (o : Fields M Λ) (q : Trial M Λ)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 angle)) (z : Range ι o)
    (hz : ∀ᵐ E ∂band o, ∀ i, ∀ᵐ x ∂angle,
      ((2*Real.pi:ℝ):ℂ) * z E i x =
        ∫ y, b i y * o.product q.n₁ q.n₂ q.v (Real.sqrt E/q.h) (x,y) ∂angle)
    (hh : 0 < q.h) :
    ‖z‖^2 = ∫ E in o.a^2..o.b^2, energyDensity o q E := by
  have he : ‖z‖ ^ 2 = ∫ E, ‖z E‖ ^ 2 ∂band o := by
    have h := congr_arg RCLike.re (L2.inner_def (𝕜 := ℂ) z z)
    rw [← integral_re] at h
    · simp only [← norm_sq_eq_re_inner] at h
      exact h
    · exact L2.integrable_inner z z
  rw [he,intervalIntegral.integral_of_le (pow_le_pow_left₀ o.ha.le o.hab.le 2),
    ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  have hm : ∀ᵐ E ∂band o, E ∈ Set.Icc (o.a^2) (o.b^2) :=
    ae_restrict_mem measurableSet_Icc
  filter_upwards [hz,hm] with E hz' hE
  have lo := Real.sqrt_le_sqrt hE.1
  have hi := Real.sqrt_le_sqrt hE.2
  rw [Real.sqrt_sq o.ha.le] at lo
  rw [Real.sqrt_sq (o.ha.le.trans o.hab.le)] at hi
  rw [energyDensity,min_eq_right (div_le_div_of_nonneg_right hi hh.le),
    max_eq_right (div_le_div_of_nonneg_right lo hh.le)]
  exact normalized _ b _ hz'

#print axioms energy
#print axioms kernel_mass
#print axioms square
#print axioms normalized
end Helmholtz.P1Raw
end
