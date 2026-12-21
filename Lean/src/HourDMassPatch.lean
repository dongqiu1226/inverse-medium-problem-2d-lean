import HourDMassCells
import Helmholtz.P1S4PhasePartition

/-! The finite partition is made only over the requested output
disk. Equality of the cutoffs in one fiber gives equality of the
corresponding Riesz representatives at that point, not just a.e. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Set Filter MeasureTheory FourierTransform
open scoped Topology Real ContDiff
open Helmholtz.P1S4Actual
open Helmholtz.P1S4Rows (series value)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball)
open Helmholtz.Nontrapping.EscapeGraph (project)
open Helmholtz.Direct.Cut (Synthesis)
open Helmholtz.Paper.SmoothRows (smoothCap timeWeight gram_diag cutoff_time
  kernel_integral_bound diagonal_to_mass gram)
open Helmholtz.HourD (Operators)
open Helmholtz.WaveWindow.Control (Eligible)
variable {Y : Radial.Profile} {G : Set (Plane → ℝ)} {D : Operators}
    {m : ℝ → Plane → ℝ} {χ «ω» : ℝ → ℝ}
    {h a b S T A d k₀ : ℝ} {B : Symbol}

set_option maxHeartbeats 700000 in
theorem patch_mass (P : Physics Y G D S k₀ A d) (H : Band χ «ω» a b T)
    (X : Exit m χ «ω» S T) (M : Motion m)
    (hg : ∀ᶠ h in 𝓝[>] (0:ℝ), Eligible d (m h) ∧ m h ∈ G)
    (hb : Pure B) (hr : ∀ x ∈ footprint B, ‖x‖ + 1 ≤ S)
    (ht : TimeMajorant m χ T B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v : Weights (m h),
      ∀ E ∈ Icc (a^2) (b^2), χ E = 1 → ∀ x, ‖observed v h (D.V (m h)) S B E x‖ ≤ L := by
  obtain ⟨Z,hZ,hz⟩ := physical_window P H X M.smooth hg hb hb hr hr 0
  obtain ⟨C,hC,hc⟩ := ht
  obtain ⟨p,hp⟩ := H.smooth.continuous.norm.exists_forall_ge_of_hasCompactSupport
    H.compact.norm
  have hw (t : ℝ) (_ : t ∈ Icc (-T) T) : |«ω» t| ≤ ‖«ω» p‖ := hp t
  refine ⟨Real.sqrt (smoothCap C ‖«ω» p‖ Z),Real.sqrt_nonneg _,?_⟩
  filter_upwards [hz,hc,field_joint M hb H.profile,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with s hz' hc' hj hh hu v E he hχ x
  have hs : 0 < s := hh
  have hs' : s ≤ 1 := le_of_lt hu
  let r := observed v s (D.V (m s)) S B E x
  let W := fieldKernel m B B χ s
  have hst : ‖(χ E:ℂ)*densityPair s r r-timeKernel s «ω» W E x x‖ ≤ Z*s := by
    simpa only [Nat.cast_zero,zero_add,Real.rpow_one] using (hz'.2 v).1 E he x x
  obtain ⟨R,hR,hr'⟩ := cutoff_time (W := W) (x := x) (S := densityPair s r r) hs' H.length hZ H.stop hχ hst
  have h₁ : Continuous (fun t => W t x x) :=
    hj.comp (f := fun t : ℝ => (t,x,x)) (continuous_id.prodMk continuous_const)
  have h₂ : Continuous (timeWeight s E «ω») := by
    have := H.smooth.continuous
    unfold timeWeight
    fun_prop
  have hi := kernel_integral_bound (W := fun t => W t x x) («ω» := «ω») (E := E) hs H.length hC.le (norm_nonneg («ω» p))
    ((h₂.mul h₁).intervalIntegrable (-T) T) hw (fun t ht => hc' t ht x)
  have hneq : ((4*π*s^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hgr : gram r r = ((4*π*s^2:ℝ):ℂ)*densityPair s r r :=
    (mul_div_cancel₀ _ hneq).symm
  exact Real.le_sqrt_of_sq_le (diagonal_to_mass (M := ‖r‖^2) hs hs' (sq_nonneg _) hZ hi hr' hR (gram_diag hgr))

theorem row_sum {j : ℕ} {L : Fin j → Symbol} {x : Plane} (hb : Pure B)
    (hl : ∀ i, Pure (L i)) (hh : 0 < h) (he : ∀ ξ, B x ξ = ∑ i, L i x ξ) :
    fixedRow B h x = ∑ i, fixedRow (L i) h x := by
  apply ext_inner_right ℂ
  intro f
  rw [hb.pairs hh,sum_inner]
  simp_rw [fun i => (hl i).pairs hh x f]
  have hi (i : Fin j) : Integrable (fun ξ => value (lift (L i)) h x ξ * (𝓕 f : Signal) ξ) := by
    obtain ⟨_,_,H⟩ := Helmholtz.P1S4Actual.budget (hl i).smooth (hl i).compact
    exact H.integrable hh f x
  unfold series
  rw [← integral_finsetSum _ (fun i _ => hi i)]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [value,lift,he,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]

theorem observed_sum {j : ℕ} {L : Fin j → Symbol} {x : Plane}
    (hb : Pure B) (hl : ∀ i, Pure (L i)) (hh : 0 < h)
    (he : ∀ ξ, B x ξ = ∑ i, L i x ξ) {n : Plane → ℝ} (v : Weights n)
    (V : ℝ → Synthesis) (S E : ℝ) :
    observed v h V S B E x = ∑ i, observed v h V S (L i) E x := by
  have hr : compactRow S B h x = ∑ i, compactRow S (L i) h x := by
    change project (ball S) measurableSet_ball (fixedRow B h x) =
      ∑ i, project (ball S) measurableSet_ball (fixedRow (L i) h x)
    rw [row_sum hb hl hh he,map_sum]
  simp only [observed,hr,traceRow,map_sum,Finset.smul_sum]

#print axioms patch_mass
#print axioms observed_sum
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
