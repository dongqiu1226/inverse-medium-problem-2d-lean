import CoSidesGram

/-! Paper 4.3, 4.5. Pass the actual compact Fourier time window through the two rows. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate ContDiff
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

variable {h : ℝ} {κ S : Kernel} {A B : Mask} {x y : Plane} {K : Set Plane}
    {U : Evol} {«ω» : ℝ → ℝ}

theorem time_factors (h E : ℝ) (hw : Continuous «ω») (hc : HasCompactSupport «ω») :
    Continuous (timeWeight h E «ω») ∧ HasCompactSupport (timeWeight h E «ω») := by
  constructor
  · unfold timeWeight
    fun_prop
  apply IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
  apply closure_mono
  intro t ht hz
  exact ht (by simp [timeWeight,show «ω» t = 0 from hz])

theorem integrated_kernel (h E : ℝ) (hu : kernelCont U) (hw : Continuous «ω»)
    (hc : HasCompactSupport «ω») :
    Continuous (Function.uncurry (timeKernel h «ω» U E)) := by
  obtain ⟨hp,hpc⟩ := time_factors h E hw hc
  exact continuous_const.mul (integrated_cont (F:=fun v : Plane × Plane ↦
    fun t ↦ U t v.1 v.2) hp hpc ((show Continuous _ from hu).comp continuous_swap))

theorem row_joint (ha : GoodRow h κ A x K) (hu : kernelCont U) :
    Continuous (fun q : ℝ × Plane ↦ leftTest h κ A x (fun w ↦ U q.1 w q.2)) := by
  unfold kernelCont at hu
  exact row_cont (F:=fun q : ℝ × Plane ↦ fun w ↦ U q.1 w q.2)
    x (A.1 x:ℂ) ha.2.1 ha.2.2.1 (hu.comp
      ((continuous_fst.fst).prodMk (continuous_snd.prodMk continuous_fst.snd)))

theorem localized_cont (ha : GoodRow h κ A x K) (hb : GoodRow h κ B y K)
    (hu : kernelCont U) : Continuous (fun t ↦ localizedAB h κ A B U t x y) :=
  row_cont (F:=fun t z ↦ leftTest h κ A x (fun w ↦ U t w z)) y (B.1 y:ℂ)
    (g:=fun z ↦ conj (left h κ B.2 y z)) hb.2.1.star
    (conj_compact hb.2.2.1) (row_joint ha hu)

theorem time_window_commutes (ha : GoodRow h κ A x K) (hb : GoodRow h κ B y K)
    (hu : kernelCont U) (hw : Continuous «ω») (hc : HasCompactSupport «ω») (E : ℝ) :
    sidesAB h κ A B x y (timeKernel h «ω» U E) =
      timeKernel h «ω» (localizedAB h κ A B U) E x y := by
  obtain ⟨hp,hpc⟩ := time_factors h E hw hc
  let p := timeWeight h E «ω»
  let c := ((2*Real.pi*h:ℝ):ℂ)⁻¹
  let F := fun t z ↦ leftTest h κ A x (fun w ↦ U t w z)
  have hl (z : Plane) :
      leftTest h κ A x (fun w ↦ timeKernel h «ω» U E w z) =
      c * ∫ t : ℝ, p t * F t z := by
    unfold kernelCont at hu
    change leftTest h κ A x (fun w ↦ c * ∫ t : ℝ, p t * U t w z) = _
    rw [leftTest_mul]
    exact congrArg (c * ·) (row_integrates (F:=fun t w ↦ U t w z)
      x (A.1 x:ℂ) ha.2.1 ha.2.2.1 hp hpc
      (hu.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
  unfold sidesAB
  simp_rw [hl,rightTest_mul]
  exact congrArg (c * ·) (row_integrates (F:=F) y (B.1 y:ℂ)
    (g:=fun z ↦ conj (left h κ B.2 y z)) hb.2.1.star
    (conj_compact hb.2.2.1) hp hpc (row_joint ha hu))

#print axioms time_factors
#print axioms integrated_kernel
#print axioms row_joint
#print axioms localized_cont
#print axioms time_window_commutes
end Helmholtz.Paper.SmoothRows
end
