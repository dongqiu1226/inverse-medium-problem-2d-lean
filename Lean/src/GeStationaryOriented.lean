import GeStationaryRadial

/-!
Lemma 5.7, lines 1887 and 1905–1909. Classification C.
Off the diagonal the two capped densities are exactly the two
inverse-square incidence factors in the leading kernel. The null
diagonal is removed only inside the integrals.
-/

noncomputable section
namespace Helmholtz.Paper.Stationary.Polar
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

variable {R c : ℝ} {F : Optics} {v : Contrast}

theorem oriented_identity (hr : 1 < R) (h : Geometry F R c)
    {x : Plane} (hx : x ∈ D)
    (hi : Integrable (fun z ↦ source v z / F.jacobi (x,z)) volume) :
    (∫ z, oneRow F c v x true z) + (∫ z, oneRow F c v x false z) =
      32*π*(∫ z, model F false false (x,z)*v z ∂area) := by
  rw [← integral_add (row_integrable h hi true) (row_integrable h hi false)]
  unfold area
  rw [← integral_indicator measurableSet_ball,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne (volume : Measure Plane) x] with z hn
  by_cases hz : z ∈ D
  · have hq : Distinct R (x,z) := ⟨disk_subset hr hx,disk_subset hr hz,hn.symm⟩
    rw [indicator_of_mem hz,oneRow,oneRow,density_exact h hq,density_exact h hq,
      source,indicator_of_mem hz,model,Fintype.sum_bool]
    simp only [oneSide,multiplier,Bool.false_eq_true,if_false]
    have hh := h.1
    have hj := (mul_pos hh hq.gap).trans_le (h.2.2.2.2 (x,z) hq).1
    have hm (e : Bool) : 0 < F.mu (x,z) e :=
      hh.trans_le ((h.2.2.2.2 (x,z) hq).2 e).2.2.1
    have h₀ := hm false
    have h₁ := hm true
    field_simp
    <;> ring
  · simp [indicator_of_notMem hz,oneRow,source,hz]

variable {n : Medium} {u : Rays} {τ : ExitTimes} {b : ℝ}
  {Q : Entry} {P : Center} {S : Set Medium} {J : Medium → Contrast → InData b}

theorem oriented_row (hr : 1 < R) (h : Geometry F R c)
    (hn : n ∈ S) (hrep : RayRepresentation S b u τ J)
    (hq : PullbackNull b Q) (hp : Through n τ Q P)
    (hl : PolarLaw n u τ Q P (spreading F))
    (hw : Matches F c n u τ Q P) (hv : Supported v)
    {g : InData b} (hg : ∀ᵐ q ∂incomingMeasure b, g q = weight c q*J n v q) :
    ∀ᵐ x ∂area, (∫ θ, g (Q x θ) ∂circle) =
      32*π*(∫ z, model F false false (x,z)*v z ∂area) := by
  have hi := radial_rows hr h v
  filter_upwards [weighted_rows h hl hw hi,split_ray hn hrep hq hp hv,
    hq _ hg,hi,ae_restrict_mem measurableSet_ball] with x hh hx h₀ h₁ hd
  have he : (fun θ ↦ g (Q x θ)) =ᵐ[circle] fun θ ↦
      weight c (Q x θ)*segment n u τ Q P v x true θ +
        weight c (Q x θ)*segment n u τ Q P v x false θ := by
    filter_upwards [h₀,hx] with θ hθ hθ'
    rw [hθ,hθ',mul_add]
  rw [integral_congr_ae he,integral_add (hh true).1 (hh false).1,
    (hh true).2,(hh false).2,oriented_identity hr h hd h₁]

#print axioms oriented_identity
#print axioms oriented_row
end Helmholtz.Paper.Stationary.Polar
end
