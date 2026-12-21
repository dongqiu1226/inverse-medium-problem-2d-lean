import WFC1NextPlateau

/-! Reading off the canonical relation at an arbitrary prescribed
half-wave time. A path parameter is not the physical half-wave time. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere

variable {M : Model ℂ} {«λ₀» T : ℝ} {x : PhasePt} {V : Set PhasePt}

def Leg (M : Model ℂ) («λ₀» ρ : ℝ) (X : ℝ → PhasePt) (t : ℝ → ℝ) (s : ℝ) :=
  ‖(X s).2‖^2 = ρ^2*(1+M.r (X s).1) ∧
  HasDerivAt t (2*«λ₀»*(1+M.r (X s).1)) s ∧
  HasDerivAt (fun a => (X a).1) ((-2/ρ) • (X s).2) s ∧
  HasDerivAt (fun a => (X a).2) ((-ρ) • riesz ℂ (fderiv ℝ M.r (X s).1)) s

def Hit (M : Model ℂ) («λ₀» s : ℝ) (x y : PhasePt) :=
  ∃ (ρ b : ℝ) (X : ℝ → PhasePt) (t : ℝ → ℝ), 0 < ρ ∧ 0 ≤ b ∧
    X 0 = x ∧ X b = y ∧ t 0 = 0 ∧ t b = s ∧ ∀ r ∈ Icc 0 b, Leg M «λ₀» ρ X t r

theorem hit_at (hp : BackPath M «λ₀» T x V) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ∃ y ∈ V, Hit M «λ₀» s x y := by
  obtain ⟨ρ,b,X,t,hρ,hb,hx,hz,hT,h⟩ := hp
  have hc : ContinuousOn t (Icc 0 b) :=
    fun r hr => (h r hr).2.1.continuousAt.continuousWithinAt
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc hb.le hc
    (show s ∈ Icc (t 0) (t b) from ⟨hz.trans_le hs.1,hs.2.trans hT⟩)
  refine ⟨X r,(h r hr).2.2.2.2 (he.trans_le hs.2),ρ,r,X,t,hρ,hr.1,hx,rfl,hz,he,?_⟩
  intro u hu
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := h u ⟨hu.1,hu.2.trans hr.2⟩
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem leg_norm (bg : M.Background) {ρ : ℝ} {X : ℝ → PhasePt} {t : ℝ → ℝ}
    {s : ℝ} (hρ : 0 < ρ) (h : Leg M «λ₀» ρ X t s) :
    radialNorm M (X s) = ρ := by
  have hp := index_pos bg (X s).1
  rw [radialNorm,div_eq_iff (Real.sqrt_pos.mpr hp).ne']
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hρ.le (Real.sqrt_nonneg _))).mp
  rw [h.1,mul_pow,Real.sq_sqrt hp.le]

theorem hit_preserves (bg : M.Background) {s : ℝ} {y : PhasePt}
    (h : Hit M «λ₀» s x y) : radialNorm M x = radialNorm M y := by
  obtain ⟨ρ,b,X,t,hρ,hb,rfl,rfl,_,_,hh⟩ := h
  exact (leg_norm bg hρ (hh 0 (left_mem_Icc.mpr hb))).trans
    (leg_norm bg hρ (hh b (right_mem_Icc.mpr hb))).symm

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface
end
