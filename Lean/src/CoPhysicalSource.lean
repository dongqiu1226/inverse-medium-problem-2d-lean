import CoSourceProduct
import HelmholtzDifference

/- Paper lines 430, 1061–1067. Both angular solutions are tested
against the same incoming wave. The positive source below corresponds
to the smoothed field MINUS the unsmoothed one. The displayed Δ in
the manuscript has the opposite sign. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Concentration.LocalResolvent
open Helmholtz.Concentration.Virial

def angleDirection (t : ℝ) : Plane := !₂[Real.cos t, Real.sin t]

def planeWaves (k : ℝ) (g : CircleL2) : Wave :=
  synthesisValue (fun x θ => Complex.exp (((k * inner ℝ x (angleDirection θ):ℝ):ℂ)*Complex.I)) g

def totalSolution (n : Medium) (k : ℝ) (u : Total) : Prop :=
  ∀ g : CircleL2,
    Continuous (synthesisValue u g) ∧
    equation (1/k) n (synthesisValue u g) 0 ∧
    radiates (1/k) (synthesisValue u g-planeWaves k g)

def sourceWave (n m : Medium) (v : Total) (g : CircleL2) :=
  errorSource n m (synthesisValue v g)

def differenceWave (u v : Total) (g : CircleL2) :=
  synthesisValue v g - synthesisValue u g

def agreesOn (u : Wave) (f : Space) (R : ℝ) : Prop :=
  ∀ᵐ x : Plane, ‖x‖ ≤ R → f x = u x

theorem physical_difference {n m : Medium} {k : ℝ} {u v : Total}
    (hu : totalSolution n k u) (hv : totalSolution m k v)
    (g : CircleL2) :
    Continuous (differenceWave u v g) ∧
    forced (1/k) n (differenceWave u v g) (sourceWave n m v g) ∧
    radiates (1/k) (differenceWave u v g) := by
  obtain ⟨h₀,h₁,h₂⟩ := hu g
  obtain ⟨h₃,h₄,h₅⟩ := hv g
  exact ⟨h₃.sub h₀,equation_difference h₁ h₄,common_incident h₅ h₂⟩

theorem same_support {n m : Medium} {R : ℝ}
    (hn : flatOutside n R) (hm : flatOutside m R)
    {x : Plane} (he : m x ≠ n x) : ‖x‖ ≤ R := by
  by_contra! h
  exact he ((hm x h).trans (hn x h).symm)

theorem source_representative {n m : Medium} {R : ℝ}
    (hn : flatOutside n R) (hm : flatOutside m R)
    (hc : Continuous n) (hd : Continuous m)
    {v : Total} {k : ℝ} (hv : totalSolution m k v)
    {V : Synthesis} {g : CircleL2} (hV : agreesOn (synthesisValue v g) (V g) R) :
    ∃ f : Space, (∀ᵐ x : Plane, f x = sourceWave n m v g x) ∧
      sourceFor n m (V g) f ∧ tsupport (sourceWave n m v g) ⊆ closedBall (0:Plane) R := by
  have hs : tsupport (sourceWave n m v g) ⊆ closedBall (0:Plane) R :=
    errorSource_supported hn hm _
  have hcont : Continuous (sourceWave n m v g) :=
    ((Complex.continuous_ofReal.comp hd).sub
      (Complex.continuous_ofReal.comp hc)).mul (hv g).1
  have hk : HasCompactSupport (sourceWave n m v g) :=
    (isCompact_closedBall (0:Plane) R).of_isClosed_subset (isClosed_tsupport _) hs
  have hp : MemLp (sourceWave n m v g) 2 volume := hcont.memLp_of_hasCompactSupport hk
  refine ⟨hp.toLp _,hp.coeFn_toLp,?_,hs⟩
  filter_upwards [hp.coeFn_toLp,hV] with x hx he
  rw [hx,sourceWave,errorSource,Complex.ofReal_sub]
  by_cases h : m x = n x
  · simp [h]
  rw [he (same_support hn hm h)]

#print axioms physical_difference
#print axioms same_support
#print axioms source_representative
end Helmholtz.Paper.SmoothRows
end
