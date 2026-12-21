import RadialConvexity
import OpticalLength

/- Ray and distance statements for the same small medium. The choice
of metric in the variational problem is the one in the flow equation.
Uniqueness refers to the energy-one trajectory and time. Different
parametrizations of the length minimizer have the same cost. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def opticalMinimum (m : Plane → ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
    ∃ X P : ℝ → Plane, ∃ t ∈ Ioc (0:ℝ) 2, X 0 = x ∧ X t = y ∧
      solves m X P ∧ energy m X P 0 = 1 ∧ (∀ u ∈ Icc 0 t, ‖X u‖ ≤ 1/3) ∧
      IsLeast (values m x y) (2*t) ∧ sInf (values m x y) = 2*t ∧
      ∀ Y Q : ℝ → Plane, ∀ s : ℝ, 0 < s → Y 0 = x → Y s = y →
        solves m Y Q → energy m Y Q 0 = 1 → t = s ∧ X = Y ∧ P = Q

theorem collar_optics {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (hs : tsupport g ⊆ collar)
    (hj : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000) :
    let m := fun z => 1 + g z
    Coefficient m 2 ∧ (∀ z, 1/2 ≤ m z ∧ m z ≤ 2) ∧
      allLaunches m ∧ escapes m ∧ hitUnique m ∧ opticalMinimum m := by
  let m := fun z => 1 + g z
  obtain ⟨hc,hval,ha,he,hu,hv⟩ := collar_geometry hg hs hj
  obtain ⟨_,h₀,h₁,_,_,hf,hD⟩ := small_control hg hj
  have hconn := connects_radial (by norm_num : (1:ℝ)/3 ≤ 1/2) hc hv hu h₀ h₁ hf hD
  exact ⟨hc,hval,ha,he,hu,fun _ hx _ hy hxy =>
    connecting_minimum hc (fun z => (hval z).1) hf hD hconn hx hy hxy⟩

theorem small_optics {g : Plane → ℝ} (hg : ContDiff ℝ 2 g) (hs : tsupport g ⊆ K)
    (hj : ∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000) :
    let m := fun z => 1 + g z
    Coefficient m 2 ∧ (∀ z, 1/2 ≤ m z ∧ m z ≤ 2) ∧
      allLaunches m ∧ escapes m ∧ hitUnique m ∧ opticalMinimum m :=
  collar_optics hg (hs.trans disk_collar) hj

theorem transit_minimum {f : Plane → ℝ} {a : ℝ} (h : opticalMinimum (medium f a))
    {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) :
    ∃ X P : ℝ → Plane, ∃ t ∈ Ioc (0:ℝ) 2, X 0 = x ∧ X t = y ∧
      solves (medium f a) X P ∧ energy (medium f a) X P 0 = 1 ∧
      IsLeast (values (medium f a) x y) (2*t) ∧ transit f a x y = 2*t := by
  obtain ⟨X,P,t,ht,hx',hy',hs,he,_,hl,hd,_⟩ := h x hx y hy hxy
  refine ⟨X,P,t,ht,hx',hy',hs,he,hl,?_⟩
  rw [transit,distance_eq,← medium_eq]
  exact hd

#print axioms collar_optics
#print axioms small_optics
#print axioms transit_minimum
end Helmholtz.Concentration.Virial
end
