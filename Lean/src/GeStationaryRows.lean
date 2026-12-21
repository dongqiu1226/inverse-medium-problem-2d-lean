import GeStationaryEntry

/-!
Lemma 5.7, lines 1905–1909. Classification C.
Apply the ordinary optical polar law to the weighted planar function
individually for each orientation. The density factor n and the
Jacobi factor cancel inside the integral.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {F : Optics} {n : Medium} {u : Rays} {τ : ExitTimes}
  {Q : Entry} {P : Center} {R c : ℝ} {v : Contrast}

theorem weighted_rows (h : Geometry F R c)
    (hl : PolarLaw n u τ Q P (spreading F)) (hw : Matches F c n u τ Q P)
    (hi : ∀ᵐ x ∂area, Integrable (fun z ↦ source v z / F.jacobi (x,z)) volume) :
    ∀ᵐ x ∂area, ∀ e : Bool,
      let G := fun θ ↦ weight c (Q x θ)*RayForms.segment n u τ Q P v x e θ
      Integrable G circle ∧ (∫ θ, G θ ∂circle) = ∫ z, oneRow F c v x e z := by
  filter_upwards [hl,hw,hi] with x hx hw' hi'
  intro e
  let f := fun z ↦ oneRow F c v x e z / n.n z
  have hm : Measurable f := (row_meas h v x e).div n.cont.measurable
  have hs (y : Plane) (hy : 1 ≤ ‖y‖) : f y = 0 := by
    have hd : y ∉ D := by simpa [D,mem_ball] using hy
    simp [f,oneRow,source,hd]
  have he : (fun z ↦ f z*n.n z) = oneRow F c v x e := by
    funext z
    exact div_mul_cancel₀ _ (n.pos z).ne'
  have ht : Integrable (fun z ↦ f z*n.n z) volume := by
    rw [he]
    exact row_integrable h hi' e
  obtain ⟨hu,hv⟩ := (hx e).2 f hm hs ht
  let H := fun θ ↦ ∫ t in Ioc 0 (duration n τ Q P x θ e),
    f (point n u Q P x θ e t) * spreading F x (point n u Q P x θ e t)
  have hg : H =ᵐ[circle] fun θ ↦ weight c (Q x θ)*RayForms.segment n u τ Q P v x e θ := by
    filter_upwards [(hx e).1,hw' e] with θ hθ hθ'
    rw [RayForms.segment,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hθ,hθ'] with t hj hw''
    let z := point n u Q P x θ e t
    change F.jacobi (x,z) ≠ 0 at hj
    change (density F c e (x,z)*(source v z/F.jacobi (x,z))/n.n z)*
      F.jacobi (x,z) = weight c (Q x θ)*(source v z/n.n z)
    by_cases hz : z ∈ D
    · rw [hw'' hz]
      field_simp [hj,(n.pos z).ne']
    · simp [source,hz]
  refine ⟨hu.congr hg,(integral_congr_ae hg.symm).trans ?_⟩
  exact hv.trans (by rw [he])

#print axioms weighted_rows
end Helmholtz.Paper.Stationary.Polar
end
