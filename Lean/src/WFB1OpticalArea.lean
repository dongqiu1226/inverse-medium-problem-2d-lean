import WFB1GlobalJacobi
import WFB1JacobiExpansion
import P1S5AveragedRow

/-!
Class C, Lemma 5.5, source/main.tex 1636–1662.
Supply the Jacobi coefficient in the actual polar interface. The
independent data are D, the weight product, and the curvature of the
ray. The area factor and its continuity are conclusions.
-/
noncomputable section
namespace Helmholtz.WFB1.Jacobi
open Helmholtz.Data Helmholtz.P1S5Polar Helmholtz.P1S5Symbol
open Helmholtz.Interfaces.RayForms Helmholtz.Interfaces.RayCompactness
open Set Metric
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000

/-- Classical scalar IVP sampled in optical time. -/
def FieldAt (d : ℝ) (K : Path) (J : ℝ) : Prop :=
  0 < d ∧ ∃ k j p : ℝ → ℝ, ContinuousOn k (Icc 0 d) ∧
    (∀ t : I, K t = k (d*t)) ∧
    (∀ s ∈ Icc 0 d, HasDerivAt j (p s) s) ∧
    (∀ s ∈ Icc 0 d, HasDerivAt p (-(k s * j s)) s) ∧
    j 0 = 0 ∧ p 0 = 1 ∧ j d = J

def coeff (g : Coeffs) (K : Polar → Path) : Coeffs :=
  { g with b₁ := fun p ↦ correction p.2.1 ((g.D p * g.D p) • K p) }

theorem field_value {d J : ℝ} {K : Path} (h : FieldAt d K J) :
    J = d * solve ((d*d) • K) 1 := by
  obtain ⟨hd,k,j,p,hk,he,hj,hp,h₀,h₁,rfl⟩ := h
  have hm (t : I) : ((d*d) • K) t = d^2 * k (d*t) := by
    rw [ContinuousMap.smul_apply,smul_eq_mul,he,sq]
  have hu := physical_jacobi hd hk hj hp h₀ h₁ (system_unit_all _) hm 1
  change j (d*1) / d = _ at hu
  rw [mul_one] at hu
  exact (div_eq_iff hd.ne').mp hu |>.trans (mul_comm _ _)

theorem field_flip {d J L : ℝ} {K R : Path}
    (h : FieldAt d K J) (g : FieldAt d R L)
    (hr : ∀ t : I, R (unitInterval.symm t) = K t) : J = L := by
  obtain ⟨hd,k,j,p,_,he,hj,hp,h₀,h₁,rfl⟩ := h
  obtain ⟨_,l,u,v,_,hf,hu,hv,h₂,h₃,rfl⟩ := g
  apply reverse_endpoint hd.le _ hj hp hu hv h₀ h₁ h₂ h₃
  intro s hs
  let t : I := ⟨s/d, div_nonneg hs.1 hd.le, (div_le_one hd).mpr hs.2⟩
  have ht : d * (t:ℝ) = s := mul_div_cancel₀ s hd.ne'
  have ht' : d * ((unitInterval.symm t : I):ℝ) = d-s := by
    change d*(1-(t:ℝ)) = d-s
    rw [mul_sub,mul_one,ht]
  have hi := hr t
  rw [hf,he,ht',ht] at hi
  exact hi

theorem coeff_area (g : Coeffs) (K : Polar → Path) (p : Polar) :
    (coeff g K).J p = solve (((p.2.1 * g.D p)*(p.2.1 * g.D p)) • K p) 1 := by
  have he : ((p.2.1 * g.D p)*(p.2.1 * g.D p)) • K p =
      (p.2.1*p.2.1) • ((g.D p * g.D p) • K p) := by
    rw [smul_smul]
    congr 1
    ring
  rw [he]
  exact (endpoint_expansion (system_unit_all _)).symm

theorem optical_identity {r : ℝ} {n : Medium} {j : Helmholtz.Interfaces.RayForms.Kernel}
    (g : Coeffs) (K : Polar → Path)
    (h : ∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
      FieldAt (radius (x,y) * g.D (coords (x,y))) (K (coords (x,y))) (j y x))
    (hw : ∀ x ∈ ball (0:Plane) r, ∀ y ∈ D, x ≠ y →
      (fourth n x)⁻¹ * (fourth n y)⁻¹ = g.W (coords (x,y))) :
    OpticalIdentity r n j (coeff g K) := by
  intro x hx y hy hxy
  refine ⟨?_,hw x hx y hy hxy⟩
  rw [field_value (h x hx y hy hxy),coeff_area]
  rfl

theorem variable_area {A : Type*} [MetricSpace A] {s : ℝ}
    (G : A → Coeffs) (K : A → Polar → Path)
    (hd : ∀ p : Joint, p.1 ≠ p.2 → ‖p.1‖ ≤ s → ‖p.2‖ ≤ s →
      Continuous (fun a ↦ (G a).D (coords p)))
    (hk : ∀ p : Joint, p.1 ≠ p.2 → ‖p.1‖ ≤ s → ‖p.2‖ ≤ s →
      Continuous (fun a ↦ K a (coords p))) :
    VariableArea s (fun a ↦ coeff (G a) (K a)) := by
  intro p he hx hy
  have hD := hd p he hx hy
  have hK := hk p he hx hy
  have h₁ : Continuous (fun a ↦ (coords p).2.1 * (G a).D (coords p)) :=
    continuous_const.mul hD
  have hm := (h₁.mul h₁).smul hK
  have hs : Continuous solve := continuous_iff_continuousAt.mpr fun F ↦
    (solve_regular (m:=2) (system_unit_all F)).continuousAt
  simp_rw [coeff_area]
  exact hD.mul ((ContinuousMap.evalCLM ℝ (1:I) : Path →L[ℝ] ℝ).continuous.comp (hs.comp hm))

#print axioms field_value
#print axioms field_flip
#print axioms coeff_area
#print axioms optical_identity
#print axioms variable_area
end Helmholtz.WFB1.Jacobi
end
