import GeRealParameter

/-!
Appendix B.2, lines 2960–2987. Classification C.
Use the simple transverse root at the initial endpoint in place of a
stationarity assumption. Conservation of energy determines the second
component, including all complex correction terms.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

abbrev BaseGradient := Fin 2 → ℕ → ℝ → ℂ

def baseTable (θ : ℝ) (g : BaseGradient) : VectorTable :=
  fun l i => nc (g l i) θ

def fixedGradient (J : ℕ) (θ : ℝ) (G : VRows) (g : BaseGradient) : Prop :=
  ∀ l, equalRows J θ (G l) (fun i => inAngle (g l i))

theorem initial_wave {θ : ℝ} {g : BaseGradient}
    (h₀ : g 0 0 = ca) (h₁ : g 1 0 = sa) :
    PlaneWave θ (baseTable θ g) := by
  have hc : HasDerivAt ca (-sa θ) θ := by
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_neg] using!
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
  have hs : HasDerivAt sa (ca θ) θ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
  unfold PlaneWave baseTable
  simp [h₀,h₁,nc_zero,nc_one,hc.deriv,hs.deriv]

theorem initial_table {J : ℕ} {θ : ℝ} {p : P} {G : VRows} {g : BaseGradient}
    (hp : Vanish 1 p) (h : fixedGradient J θ G g) :
    ∀ l, Match J (vseries J p θ G l) (gradJet J p (baseTable θ g) l) := by
  intro l
  rw [vseries,series_congr p (h l)]
  exact frozen J hp θ (g l)

theorem initial_alignment {J : ℕ} {θ : ℝ} {G : VRows} {g : BaseGradient}
    {v : Momentum} {a : ScalarRows}
    (h : fixedGradient J θ G g) (h₀ : g 0 0 = ca) (h₁ : g 1 0 = sa)
    (hcos : v 0 0 = ca θ) (hsin : v 1 0 = sa θ)
    (hv : ∀ l, SmoothAt J (v l) 0)
    (ha : ∀ i ≤ J, SmoothAt J (a i) 0) (hg : regularV J θ G)
    (he : kinetic v =ᶠ[𝓝 (0:ℝ)] polynomialReal J a)
    (heik : equalRows J θ (plain a) (productRows G G)) :
    ∃ b : ℕ → ℂ, ∀ l, Match J (vseries J (correction J b) θ G l) (vStamp J v l) := by
  have hkin := real_energy hv ha he
  have hmatch (b : ℕ → ℂ) := initial_table (correction_zero J b) h
  have hnorm (b : ℕ → ℂ) :
      Match J (dot (gradJet J (correction J b) (baseTable θ g))
        (gradJet J (correction J b) (baseTable θ g)))
        (dot (vStamp J v) (vStamp J v)) := by
    have hq := product_match (correction_zero J b) hg hg heik
    rw [plain_eval] at hq
    exact (dot_match (hmatch b) (hmatch b)).symm.trans (hq.symm.trans hkin.symm)
  obtain ⟨b,hb⟩ := align_initial J (initial_wave h₀ h₁)
    (initial_points J hcos hsin) hnorm
  exact ⟨b,fun l => (hmatch b l).trans (hb l)⟩

theorem hessian_vanish {J : ℕ} {p : P} {θ : ℝ} {H : HRows}
    (hp : Vanish 1 p) (hh : ∀ l i, H l i 0 0 θ = 0) :
    ∀ l i, Vanish 1 (hseries J p θ H l i) := by
  intro l i j hj
  rw [show j = 0 by omega,hseries,vseries,series_base J hp,hh]

#print axioms initial_wave
#print axioms initial_table
#print axioms initial_alignment
#print axioms hessian_vanish
end Helmholtz.Concentration.BTwo.Ge
end
