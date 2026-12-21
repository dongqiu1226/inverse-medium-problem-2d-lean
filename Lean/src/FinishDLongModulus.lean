import FinishDLongSpectral
import Helmholtz.P1S4CorePoint

/-! Uniform continuity in the incoming spatial variable on balls
of radius h r². The uncut row is read through the resolvent, while
the cut row follows from the Fourier row Lipschitz estimate. -/
noncomputable section
open Set Filter Topology MeasureTheory ContinuousLinearMap
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.ShortSymbol
open Helmholtz.P1S4Actual Helmholtz.P1S4Embed Helmholtz.P1S4Resolvent
open Helmholtz.P1S4Calculus Helmholtz.P1S4Profile
open scoped Real InnerProduct
namespace Helmholtz.P1S4Local

variable {m : ℝ → Plane → ℝ} {χ : ℝ → ℝ} {b e : Symbol}

theorem core_input_modulus (hm : Smoothing m) (H : Profile χ) (hb : Pure b) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x y z t r,
      0 < r → r ≤ 1 → dist y z ≤ h*r^2 →
      ‖core m b χ h x y t - core m b χ h x z t‖ ≤ M*r := by
  obtain ⟨A,hA,h₁⟩ := hb.row_norm
  obtain ⟨c,C,hc,hC,h₂⟩ := hm.1
  obtain ⟨D,hD,h₃⟩ := derivative hm
  obtain ⟨B,hB,h₄⟩ := norm_bound (lift_cont H.smooth.continuous) (lift_compact H.compact)
  have hq := regular_nonneg hc hC hD.le
  refine ⟨A*(C/c*B)*regularCost c C D,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,h₂,h₃,(core_freezing hm H hb).1,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)]
    with h hh hj hk hu hone x y z t r hr hr' hs
  have hh' : 0 < h := hh
  obtain ⟨J⟩ := exists_model h hc hC hj.1.continuous hj.2
  obtain ⟨v,hv,hv'⟩ := J.read_modulus hh' (show h < 1 from hone).le hD.le
    (fun p q => hk q p)
  let L := J.J * propagator J.J (lifted χ) h (h*tau t)
  have hL : ‖L‖ ≤ C/c*B :=
    (norm_mul_le _ _).trans (mul_le_mul J.norm_J (h₄ _ _ _) (norm_nonneg _) (by positivity))
  have he : operator m χ h (h*tau t) = L * J.J† := by
    rw [operator,J.realizes,factor J.adjoint H.smooth.continuous H.compact H.positive,J.self_J]
  rw [core_mixed hb hh' hu.2 hu.1 hv he x y,core_mixed hb hh' hu.2 hu.1 hv he x z,
    ← mul_sub,← inner_sub_right,← map_sub L,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hh'.le]
  refine (mul_le_mul_of_nonneg_left (P1S4Rows.envelope (h₁ h hh' x)
    (hv' r hr.le hr' y z hs) hL) (sq_nonneg h)).trans_eq ?_
  field_simp <;> ring

theorem pure_input_modulus (he : Pure e) :
    ∃ L : ℝ, 0 < L ∧ ∀ h > 0, h ≤ 1 → Modulus (fixedRow e h) h L := by
  obtain ⟨C,R,ht⟩ := P1S4Actual.budget he.smooth he.compact
  have hc := ht.pos
  have hr := ht.radius
  have hu := P1S4Mean.unit_pos
  let L := (2*π*R+1)*C*R*Real.sqrt P1S4Mean.unitArea
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L,hL,?_⟩
  intro h hh hs r h₀ h₁ y z hy
  have hd := hy.trans (mul_le_mul_of_nonneg_left (sq_le h₀ h₁) hh.le)
  apply P1S4Rows.dual_norm (by positivity)
  intro f
  rw [inner_sub_left,he.pairs hh,he.pairs hh]
  refine (ht.compare hh hs f y z).trans ?_
  change L/h^2*dist y z*‖f‖ ≤ _
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ L/h^2)) (norm_nonneg f)).trans_eq ?_
  field_simp <;> ring

theorem paired_input_modulus (m : ℝ → Plane → ℝ) (H : Profile χ) (hb : Pure b)
    (he : Pure e) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h > 0, h ≤ 1 → ∀ (σ : ℝ → ℝ) x y z t r,
      0 < r → r ≤ 1 → dist y z ≤ h*r^2 →
      ‖paired m b e χ σ h x y t - paired m b e χ σ h x z t‖ ≤ M*r := by
  obtain ⟨A,hA,ha⟩ := hb.row_norm
  obtain ⟨L,hL,hl⟩ := pure_input_modulus he
  obtain ⟨C,hC,hc⟩ := norm_bound H.smooth.continuous H.compact
  refine ⟨A*C*L,by positivity,?_⟩
  intro h hh ho σ x y z t r hr hr' hs
  let U := operator m χ h (h*tau (σ t))
  have hU : ‖U‖ ≤ C := hc _ _ _
  change ‖(h:ℂ)^2 * inner ℂ (fixedRow b h x) (U (fixedRow e h y)) -
    (h:ℂ)^2 * inner ℂ (fixedRow b h x) (U (fixedRow e h z))‖ ≤ _
  rw [← mul_sub,← inner_sub_right,← map_sub U,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (P1S4Rows.envelope (ha h hh x)
    (hl h hh ho r hr.le hr' y z hs) hU) (sq_nonneg h)).trans_eq ?_
  field_simp <;> ring

end Helmholtz.P1S4Local
end
