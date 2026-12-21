import NextA3Ready
import HourGramPhysical

/-! Gram bound for two different incoming centres. The no-return test
is needed on a single factor. Its h-dependent flow is compared directly
with the reference neighborhood, without a common-limit hypothesis. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Late
open MeasureTheory Filter Set
open scoped Real Topology ContDiff
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.P1S4Actual (Pure near physical_bound)
open Helmholtz.ShortSymbol (Symbol)
open Helmholtz.Concentration.Virial (C1Close)
open Helmholtz.Concentration.Shortening.Rounding (Fn)
open Helmholtz.Nontrapping.EscapeGraph
open Helmholtz.Nontrapping.AngularRows
open Helmholtz.Direct.Cut Helmholtz.Radial.Circle
open Helmholtz.Paper.SmoothRows hiding Phase
open Helmholtz.WFA3 (LocalShort)

variable {m n : ℝ → Plane → ℝ} {b b' e e' : Symbol} {χ «ω» α : ℝ → ℝ}
    {f w : Fn} {Z : Set Phase} {ρ γ τ T s d l u J ε : ℝ} {z p q : Phase}

theorem clock_support (hω : TimeGap.Clock «ω» T) (t : ℝ) (ht : t ∉ Icc (-T) T) :
    «ω» t = 0 :=
  hω.stop _ (le_of_not_ge (fun h => ht (abs_le.mp h)))

theorem clock_bound (hω : TimeGap.Clock «ω» T) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc (-T) T, |«ω» t| ≤ D := by
  obtain ⟨D,hD⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn
    hω.smooth.continuous.continuousOn
  exact ⟨|D|,abs_nonneg _,fun t ht => by
    simpa [Real.norm_eq_abs] using (hD t ht).trans (le_abs_self D)⟩

/-- Only the first Hamiltonian must avoid a return. The estimate on
the other factor uses the global kernel bound at every time. -/
def KernelDecay (m n : ℝ → Plane → ℝ) (e e' : Symbol) (χ : ℝ → ℝ) (T τ : ℝ) :=
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let W := fieldKernel m e e χ h
      let V := fieldKernel n e' e' χ h
      joint W ∧ joint V ∧ (∀ t, supportedPair (footprint e) (W t)) ∧
      (∀ t ∈ Icc (-T) T, π * τ ≤ |t| → ∀ x y, ‖W t x y‖ ≤ C*h) ∧
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2) ∧
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2)

theorem kernel_decay (cal : Helmholtz.P1S4Moving.Calculus) (M : Motion m) (N : Motion n)
    (H : Helmholtz.P1S4Profile.Profile χ) (hT : 0 ≤ T) (hs : 0 < s)
    (he : Pure e) (he' : Pure e') (hp : near e p s)
    (haway : ∀ᶠ h in 𝓝[>] (0:ℝ), ContDiff ℝ 1 (m h) →
      ∀ t : ℝ, π*τ ≤ |t| → |t| ≤ T →
        ¬ FlowNear (m h) (2*s) t (tsupport (Function.uncurry e)) (tsupport (Function.uncurry e))) :
    KernelDecay m n e e' χ T τ := by
  obtain ⟨_,_,_,_,hM⟩ := M.smooth.1
  obtain ⟨A,hA,h₁⟩ := physical_bound (m:=m) he he H
  obtain ⟨B,hB,h₂⟩ := physical_bound (m:=n) he' he' H
  obtain ⟨D,hD,h₃⟩ := reverse_miss cal M hT hs
    (le_refl (2*s)) he he hp hp H 1
  refine ⟨A+B+D,by positivity,?_⟩
  filter_upwards [haway,hM,field_joint M he H,field_joint N he' H,
    h₃,self_mem_nhdsWithin] with h hc hd hw hv hm hh
  have hpos : 0 < h := hh
  refine ⟨hw,hv,field_support he hpos m χ,?_,?_,?_⟩
  · intro t ht ht' x y
    have hno := hc (hd.1.of_le (by simp)) (-t)
      (by rwa [abs_neg]) (by rw [abs_neg]; exact abs_le.mpr ht)
    have h₀ := hm t (abs_le.mpr ht) hno x y
    rw [pow_one] at h₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith) hpos.le)
  · intro t _ x y
    rw [inv_pow]
    exact (h₁ h hpos t (x,y)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  intro t _ x y
  rw [inv_pow]
  exact (h₂ h hpos t (x,y)).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

set_option maxHeartbeats 900000 in
theorem diagonal_of_decay (pair : BilinearPlancherel) (M : Motion m) (N : Motion n)
    (H : Helmholtz.P1S4Profile.Profile χ) (hω : TimeGap.Clock «ω» T)
    (he : Pure e) (he' : Pure e') (hτ : 0 < τ) (loc : LocalShort m n χ e e' τ)
    (hdecay : KernelDecay m n e e' χ T τ)
    (a₀ b₀ A : ℝ) (hA : 0 ≤ A) : DiagonalEstimate m n e e' χ «ω» a₀ b₀ A := by
  have hcω : ContDiff ℝ 1 «ω» := hω.smooth.of_le (by simp)
  obtain ⟨β,hβ,hleft,hshort,hzero,hcut,hsmall⟩ := Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.split_weight hτ hcω hω.unit (clock_support hω)
  obtain ⟨K,hK,hk⟩ := local_short_operator M.smooth N.smooth H he he' he he' loc
    hshort hzero hcut hsmall
  obtain ⟨C,hC,hfields⟩ := hdecay
  obtain ⟨D,hD,hcap⟩ := clock_bound hω
  have hlong : Continuous (longWeight «ω» β) :=
    (continuous_const.sub hβ).mul (hcω.continuous.pow 2)
  obtain ⟨U,hU⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn hlong.continuousOn
  have hu : 0 ≤ U :=
    (norm_nonneg _).trans (hU 0 ⟨neg_nonpos.mpr hω.length,hω.length⟩)
  have hweight (t) (ht : t ∈ Icc (-T) T) : |longWeight «ω» β t| ≤ U := by
    simpa [Real.norm_eq_abs] using hU t ht
  let L := twoLoss a₀ b₀ A (timeCap T D C)
  have hL : 0 ≤ L := two_loss_nn _ _ hA (time_cap_nn _ hD hC.le)
  let B := diagonalCost (K+L) C U T (footprint e)
  have hb : 0 ≤ B := diagonal_cost_nonneg (add_nonneg hK.le hL) hu _ _ _
  refine ⟨Real.sqrt B + 1,by positivity,?_⟩
  filter_upwards [hk,hfields,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with h hk' hf hh hh' U₀ hprof hs hW hV
  have hpos : 0 < h := hh
  obtain ⟨Q,hQ,hq'⟩ := hk'
  obtain ⟨hw,hv,hsup,hmiss,h₁,h₂⟩ := hf
  obtain ⟨X,hX⟩ := create_measurement a₀ b₀ hprof (footprint_compact he)
    (fun x hx E => Or.inl (hs x hx E))
  have hg := gram_acts hpos hX hX
  have hdiag : ‖gramOperator h X X‖ ≤ B := by
    refine diagonal_product hpos (add_nonneg hK.le hL) hu hprof (footprint_compact he) hs
      hcω.continuous hβ hw hv hsup hg hQ (hq'.trans (le_add_of_nonneg_right hL)) ?_ ?_
    · intro x y
      have htime := two_times pair hpos (le_of_lt hh') le_rfl hA hC.le hD hprof hprof hw hv
        hcω.continuous (clock_support hω) hω.even hcap h₁ h₂ hW hV x y
      rw [Real.rpow_zero,mul_one] at htime
      exact htime.trans (le_add_of_nonneg_left hK.le)
    intro x y
    rw [split_piece h T hcω.continuous hβ hw hv]
    exact diagonal_piece hpos hC.le hu hcω.continuous hβ hleft hweight hw hv hmiss h₂ x y
  exact ⟨X,hX,hg,(norm_factor hpos hb hX hg hdiag).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))⟩

variable (S : Stage w f Z ρ τ T d γ s m n χ «ω» α b b' z)
include S

theorem Stage.input_decay (R : Ready ρ T l u J w d s ε)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε)
    (ha : Active f d γ b e e') (he : Pure e) (he' : Pure e')
    (heρ : Inside ρ e) (hp : near e p s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      let W := fieldKernel m e e χ h
      let V := fieldKernel n e' e' χ h
      joint W ∧ joint V ∧ (∀ t, supportedPair (footprint e) (W t)) ∧
      (∀ t ∈ Icc (-T) T, π * inputTime l u J d ≤ |t| → ∀ x y, ‖W t x y‖ ≤ C*h) ∧
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖W t x y‖ ≤ C*(h⁻¹)^2) ∧
      (∀ t ∈ Icc (-T) T, ∀ x y, ‖V t x y‖ ≤ C*(h⁻¹)^2) := by
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  apply kernel_decay S.calcRule M N S.profile S.time.clock.length S.win.small he he' hp
  filter_upwards [hclose] with h hc hd t ht hT
  exact R.miss ha heρ hp hc hd ht hT

set_option maxHeartbeats 800000 in
theorem Stage.input_diagonal (pair : BilinearPlancherel) (R : Ready ρ T l u J w d s ε)
    (hclose : ∀ᶠ h in 𝓝[>] (0:ℝ), C1Close (m h) w ε)
    (hm : Early.Range m l u J) (hn : Early.Range n l u J)
    (ha : Active f d γ b e e') (he : Pure e) (he' : Pure e')
    (heρ : Inside ρ e) (hp : near e p s) (hq : near e' q s)
    (a₀ b₀ A : ℝ) (hA : 0 ≤ A) : DiagonalEstimate m n e e' χ «ω» a₀ b₀ A := by
  obtain ⟨M⟩ := S.first
  obtain ⟨N⟩ := S.second
  obtain ⟨hc,hd⟩ := ha.cutoffs S.win he he' hp hq S.profile
  have loc : LocalShort m n χ e e' (inputTime l u J d) :=
    Early.uniform_local S.calcRule M N R.floor R.cap R.grad hm hn S.profile hc hd
  have hτ := input_positive R.floor R.cap R.grad S.win.radius
  have hω := S.time.clock
  exact diagonal_of_decay pair M N S.profile hω he he' hτ loc
    (S.input_decay R hclose ha he he' heρ hp) a₀ b₀ A hA

#print axioms kernel_decay
#print axioms diagonal_of_decay

end Helmholtz.Nontrapping.ShellGain.Late
end
