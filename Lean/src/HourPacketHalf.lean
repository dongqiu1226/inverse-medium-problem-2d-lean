import HourPacketCut

/- Explicit comparison between the disk compression and the full
half-time integral. Neither equality of the two kernels nor compact
support of a Fourier transform is assumed. -/
noncomputable section
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
open Filter Set MeasureTheory
open scoped Real Topology InnerProduct ContDiff ComplexConjugate
open Helmholtz.P1S4Actual (fixedRow Pure)
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Interfaces (Smoothing)
open Helmholtz.P1S4Resolvent (resolvent)
variable {χ «ω» : ℝ → ℝ} {m : ℝ → Plane → ℝ} {b d : Symbol} {S T h B : ℝ}

theorem matrix_le (J : Op) (hj : ‖J‖ ≤ B) (x y : Signal) :
    ‖inner ℂ x (J y)‖ ≤ ‖x‖*(B*‖y‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    ((J.le_opNorm y).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))) (norm_nonneg _))

theorem matrix_loss (J : Op) (hj : ‖J‖ ≤ B) (x x' y y' : Signal) :
    ‖inner ℂ x (J y) - inner ℂ x' (J y')‖ ≤
      ‖x-x'‖*(B*‖y‖) + ‖x'‖*(B*‖y-y'‖) := by
  have he : inner ℂ x (J y) - inner ℂ x' (J y') =
      inner ℂ (x-x') (J y) + inner ℂ x' (J (y-y')) := by
    rw [map_sub,inner_sub_left,inner_sub_right]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (matrix_le _ hj _ _) (matrix_le _ hj _ _))

def clipped (S : ℝ) (m : ℝ → Plane → ℝ) (b d : Symbol) (χ : ℝ → ℝ) (h : ℝ) : Kernel :=
  fun t x y => inner ℂ (compactRow S b h x) (P1S4Resolvent.operator m χ h t (compactRow S d h y))

theorem clipped_loss (H : Profile χ) (hb : Pure b) (hd : Pure d)
    (hs : ∀ x ∈ footprint b, ‖x‖ + 1 ≤ S) (ht : ∀ x ∈ footprint d, ‖x‖ + 1 ≤ S)
    (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℝ → Plane → ℝ, ∀ h > 0, ∀ t x y,
      ‖fieldKernel m b d χ h t x y - clipped S m b d χ h t x y‖ ≤ D*h^(n+1) := by
  obtain ⟨C,hC,hc⟩ := P1S4Calculus.norm_bound H.smooth.continuous H.compact
  obtain ⟨X,hX,hx⟩ := hb.row_norm
  obtain ⟨Y,hY,hy⟩ := hd.row_norm
  obtain ⟨A,hA,ha⟩ := compact_tail hb hs (n+2)
  obtain ⟨B,hB,hb'⟩ := compact_tail hd ht (n+2)
  refine ⟨A*C*Y+X*C*B,by positivity,?_⟩
  intro m h hh t x y
  refine (matrix_loss (P1S4Resolvent.operator m χ h t) (hc _ h t) (fixedRow b h x)
    (compactRow S b h x) (fixedRow d h y) (compactRow S d h y)).trans ?_
  have hx' := (compact_norm S b h x).trans (hx h hh x)
  calc
    _ ≤ A*h^(n+2)*(C*(Y/h)) + X/h*(C*(B*h^(n+2))) := by
      gcongr
      · exact ha h hh x
      · exact hy h hh y
      · exact hb' h hh y
    _ = _ := by rw [pow_add,pow_add];field_simp <;> ring

theorem time_cont (H : Profile χ) (hh : 0 < h) (J : Op) (hj : IsSelfAdjoint J) :
    Continuous (P1S4Calculus.propagator J χ h) := by
  obtain ⟨q,g,hg⟩ := H.clock
  have he : P1S4Calculus.propagator J χ h = fun t =>
      J * (P1S4Evolution.wave (P1S4Evolution.smooth J q) (-(t/h)) * P1S4Evolution.smooth J g) := by
    funext t
    simpa only [show -h * (-(t/h)) = t by field_simp] using hg.factor hj hh (-(t/h))
  rw [he]
  exact continuous_const.mul (((P1S4Evolution.wave_continuous _).comp
    ((continuous_id.div_const h).neg)).mul continuous_const)

theorem upper_loss (H : Profile χ) (hm : Smoothing m) (hb : Pure b) (hd : Pure d)
    (hs : ∀ x ∈ footprint b, ‖x‖ + 1 ≤ S) (ht : ∀ x ∈ footprint d, ‖x‖ + 1 ≤ S)
    (hw : Continuous «ω») (hk : HasCompactSupport «ω») (n : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ E x y,
      ‖upperTime h «ω» (fieldKernel m b d χ h) E x y -
        upperTime h «ω» (clipped S m b d χ h) E x y‖ ≤ D*h^n := by
  obtain ⟨C,hC,hc⟩ := clipped_loss H hb hd hs ht n
  let L := ∫ t in Ioi (0:ℝ), |«ω» t|
  have hL : 0 ≤ L := integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨C*L,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,P1S4Resolvent.resolves hm] with h hh hr E x y
  have hp : 0 < h := hh
  have hu : Continuous (P1S4Resolvent.operator m χ h) := time_cont H hp _ hr.2
  have hv : Continuous (fun t => fieldKernel m b d χ h t x y) :=
    continuous_const.inner (hu.clm_apply continuous_const)
  have hv' : Continuous (fun t => clipped S m b d χ h t x y) :=
    continuous_const.inner (hu.clm_apply continuous_const)
  have hi := time_integrable (W:=fieldKernel m b d χ h) hw hk h E x y hv
  have hi' := time_integrable (W:=clipped S m b d χ h) hw hk h E x y hv'
  rw [upperTime,upperTime,← mul_sub,← integral_sub hi.integrableOn hi'.integrableOn,
    norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hp.le]
  have he := (((show Integrable «ω» from hw.integrable_of_hasCompactSupport hk).abs.mul_const (C*h^(n+1))).integrableOn
    (s:=Ioi (0:ℝ)))
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le he ?_) (by positivity)).trans_eq ?_
  · filter_upwards with t
    simp only [Pi.sub_apply,timeIntegrand,← mul_sub,norm_mul,Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real,Real.norm_eq_abs,one_mul]
    exact mul_le_mul_of_nonneg_left (hc m h hp t x y) (abs_nonneg _)
  · rw [integral_mul_const,pow_succ]
    unfold L
    field_simp <;> ring

end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap
end
