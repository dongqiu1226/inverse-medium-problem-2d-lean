import HourFUniform

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Full simultaneous control of the directed, detector, and
upstream parts of the patch decomposition on the real frequency
window. The proof uses the chart disjunct and requires no packets. -/
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

variable {r p : ℕ} {h : LensData r p} {F : ℝ → DiskOp} {δ : ℝ}
    {A : Op ℂ LocalOp} {lee : LeeFlow (Phase ℂ)} {B : ℂ → ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : SphereChart E}

set_option maxHeartbeats 3300000 in
theorem distant_threshold (o : Optics F A lee B) (m : Margin h δ)
    (W : WeylLocal A) (rt : RoundTheory A S) (P : PairingTheory A)
    (J : ℕ) (a : ℝ) (rev : Bool) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y : Angle, ∀ n < 2*r,
      ∀ ε : ℝ, N^(-a) ≤ ε → DistantPieces h F A (select δ) S N k x y n rev ε := by
  filter_upwards [incident_uniform o m W rt rev J a,detector_uniform o m W rt P rev J a,
    response_uniform o m rt rev J a,earlier_uniform o (m.incident rev) J a] with
      N hI hD hR hE
  intro k hk x y n hn ε hε
  refine ⟨Or.inr ?_,?_,?_⟩
  · intro j hj
    exact directed_mono (hI k hk y j hj) hε
  · intro z hz j hj
    have hs : allSources h F A (select δ) rev N k z := ⟨y,n,hn,hz⟩
    have ht := hD k hk (x+az π) z hs
    have hj' := (Nat.lt_succ_self j).trans hj
    cases rev with
    | false => exact read_mono (ht (j+1) hj j hj' rfl) hε
    | true => exact read_mono (ht j hj' (j+1) hj rfl) hε
  intro l hl z hz
  have hs : allSources h F A (select δ) rev N k z := ⟨y,l,hl.trans hn,hz⟩
  exact ⟨fun i hi j hj _ _ he he' => directed_mono (hR k hk z hs i hi j hj he he') hε,
    fun i hi j hj hne => (hE k hk z hs i hi j hj hne).trans hε⟩

theorem distant_uniform (o : Optics F A lee B) (m : Margin h δ)
    (W : WeylLocal A) (rt : RoundTheory A S) (P : PairingTheory A) (J : ℕ) (a : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y : Angle, ∀ n < 2*r, ∀ rev : Bool,
      DistantPieces h F A (select δ) S N k x y n rev (N^(-a)) := by
  have hh := eventually_all.mpr (distant_threshold o m W rt P J a)
  exact hh.mono fun _ H k hk x y n hn rev => H rev k hk x y n hn _ le_rfl

theorem distant_scaled (o : Optics F A lee B) (m : Margin h δ)
    (W : WeylLocal A) (rt : RoundTheory A S) (P : PairingTheory A)
    (J : ℕ) (a : ℝ) {D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y : Angle, ∀ n < 2*r, ∀ rev : Bool,
      DistantPieces h F A (select δ) S N k x y n rev (D*N^(-a)) := by
  filter_upwards [eventually_all.mpr (distant_threshold o m W rt P J (a+1)),
    eventually_ge_atTop D⁻¹] with N H hN
  have hp := (inv_pos.mpr hD).trans_le hN
  have hi : N⁻¹ ≤ D := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hD) hN
  intro k hk x y n hn rev
  apply H rev k hk x y n hn
  rw [show -(a+1) = -a + (-1) by ring,Real.rpow_add hp,Real.rpow_neg_one,mul_comm]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
