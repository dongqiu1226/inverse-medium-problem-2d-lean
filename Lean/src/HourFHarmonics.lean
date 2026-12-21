import HourFModes

noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical ContDiff
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
open Helmholtz.Nontrapping (chart)
open Helmholtz.Instability.Sphere

/-! Derive the spectral square from the coordinate change of the
ordinary harmonic coefficients. The distributional equation is tested
against each smooth harmonic pullback. No graph of the generator or
control of a fractional derivative is an external assumption. -/
open InnerProductSpace Laplacian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : SphereChart E} {M : Model ℂ} {D : Set ℂ} {f : ℂ → Triple}
    {«λ₀» κ : ℝ} {v w : Waves area} {R : Resolution S}

theorem Confined.spatial {u : Waves area} (hu : Confined D u) (φ : C(ℂ,ℝ)) :
    Confined D (Cone.spatial φ u) := by
  obtain ⟨K,hK,hs,hz⟩ := hu
  refine ⟨K,hK,hs,?_⟩
  filter_upwards [hz,pointwise_ae area (value φ) u] with x hx hy
  intro hn
  rw [Cone.spatial,hy,hx hn,mul_zero]

theorem Confined.physical (hv : Confined D v) (hw : Confined D w)
    (bg : M.Background) (κ : ℝ) : Confined D (physicalLap M bg κ v w) :=
  ((hw.add hv).spatial (inverseIndex M bg)).smul _

theorem Confined.test (hv : Confined D v) {a b : Waves area}
    (he : ∀ᵐ x ∂area, coordinates x ∈ D → a x = b x) :
    inner ℂ a v = inner ℂ b v := by
  obtain ⟨K,hK,hs,hz⟩ := hv
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,hz] with x he hz
  by_cases hx : coordinates x ∈ K
  · rw [he (hs hx)]
  rw [hz hx,inner_zero_right,inner_zero_right]

theorem index_cancel (bg : M.Background) (v : Waves area) :
    spatial (refractive M) (spatial (inverseIndex M bg) v) = v := by
  apply Lp.ext
  filter_upwards [pointwise_ae area (value (refractive M)) (spatial (inverseIndex M bg) v),
    pointwise_ae area (value (inverseIndex M bg)) v] with x hx hy
  unfold spatial at *
  rw [hx,hy]
  have hn : ((1+M.r (coordinates x):ℝ):ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (index_pos bg _).ne'
  change ((1+M.r (coordinates x):ℝ):ℂ)*((((1+M.r (coordinates x))⁻¹:ℝ):ℂ)*v x) = v x
  rw [Complex.ofReal_inv,mul_inv_cancel_left₀ hn]

/-- Pullback of a scalar eigenfunction of the unit sphere into a
conformal coordinate system with metric λ² n |dz|². -/
def HarmonicTest (M : Model ℂ) (D : Set ℂ) («λ₀» : ℝ) (j : ℕ) (Y : SmoothPlane) :=
  ∀ z ∈ D, -(Δ (Y.val : ℂ → ℂ) z) =
    (eigenLap «λ₀» j:ℂ) * ((1+M.r z:ℝ):ℂ) * Y.val z

theorem harmonic_test_ae {Y : SmoothPlane} {j : ℕ} (hY : HarmonicTest M D «λ₀» j Y)
    (s : ℝ) :
    ∀ᵐ x ∂area, coordinates x ∈ D →
      (freeTrace s Y + projectSmooth Y) x =
        (((s^2*eigenLap «λ₀» j:ℝ):ℂ) • spatial (refractive M) (projectSmooth Y)) x := by
  let c := ((s^2*eigenLap «λ₀» j:ℝ):ℂ)
  filter_upwards [Lp.coeFn_add (freeTrace s Y) (projectSmooth Y),
    Lp.coeFn_smul c (spatial (refractive M) (projectSmooth Y)),
    pointwise_ae area (value (refractive M)) (projectSmooth Y),
    embed_ae area ((freeSmooth s Y).comp coordinates),embed_ae area (Y.val.comp coordinates)]
      with x ha hs hp hf hy
  intro hx
  have h₁ : freeTrace s Y x = kinetic s Y.val (coordinates x) := hf
  have h₂ : projectSmooth Y x = Y.val (coordinates x) := hy
  change _ = (c • spatial (refractive M) (projectSmooth Y)) x
  rw [ha,Pi.add_apply,hs,Pi.smul_apply,smul_eq_mul,spatial,hp,h₁,h₂,kinetic,sub_add_cancel,
    Complex.real_smul,Complex.ofReal_neg,neg_mul,neg_mul_eq_mul_neg,hY _ hx]
  simp only [value,refractive,ContinuousMap.coe_mk,c,Complex.ofReal_mul]
  ring

theorem harmonic_weak {Y : SmoothPlane} {j : ℕ} (hY : HarmonicTest M D «λ₀» j Y)
    (bg : M.Background) (hk : 0 < κ) (hv : Confined D v)
    (hw : ∀ φ : SmoothPlane, inner ℂ (freeTrace κ⁻¹ φ) v = inner ℂ (projectSmooth φ) w) :
    inner ℂ (projectSmooth Y) (spatial (refractive M) (physicalLap M bg κ v w)) =
      (eigenLap «λ₀» j:ℂ) * inner ℂ (projectSmooth Y) (spatial (refractive M) v) := by
  have he := hv.test (harmonic_test_ae hY κ⁻¹)
  rw [inner_add_left,hw Y,← inner_add_right,inner_smul_left,Complex.conj_ofReal,
    ← adjoint_inner_right,spatial_self] at he
  rw [physicalLap,map_smul,index_cancel,inner_smul_right,he,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_inv]
  have hn : (κ:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  field_simp <;> ring

/-- L² change of variables and the classical spherical harmonic
formula in any conformal chart. A basis coefficient may absorb a
constant normalization into its harmonic test. -/
structure CoordinateSystem (R : Resolution S) (M : Model ℂ) («λ₀» : ℝ)
    (D : Set ℂ) (f : ℂ → Triple) where
  lift : Waves area →L[ℂ] E
  read : E →L[ℂ] Waves area
  restriction : ∀ u, ∀ᵐ x ∂area, coordinates x ∈ D → read (lift u) x = u x
  antipodal : ∀ τ : ℂ → ℂ, Isometry τ → ∀ u, ∀ᵐ x ∂area, coordinates x ∈ D →
    τ (coordinates x) ∈ D → f (τ (coordinates x)) = -f (coordinates x) →
    read (S.P (lift u)) x = extendDisk u (τ (coordinates x))
  coefficients : ∀ j m : ℕ, ∃ Y : SmoothPlane, HarmonicTest M D «λ₀» j Y ∧
    ∀ v, Confined D v → R.coeff j m (lift v) =
      inner ℂ (projectSmooth Y) (spatial (refractive M) v)

def CoordinateSystem.atlas (c : CoordinateSystem R M «λ₀» D f)
    (bg : M.Background) («hλ» : 0 < «λ₀») : Atlas S M bg «λ₀» D f where
  lift := c.lift
  read := c.read
  restriction := c.restriction
  antipodal := c.antipodal
  unitary := R.unitary
  square := by
    intro κ hk v w hv hw he
    apply R.square «hλ»
    intro j
    rw [← map_smul]
    apply R.separate
    intro m
    obtain ⟨Y,hY,hc⟩ := c.coefficients j m
    rw [map_smul,smul_eq_mul,hc _ hv,hc _ (hv.physical hw bg κ)]
    exact harmonic_weak hY bg hk hv he

end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip
end
