import CoStoneBridge

/- Lemma 4.5. Output of the short and long estimates is a bound
for one actual angular row. Values of S and U are determined before
selecting either cutoff. No input on a row norm is used. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut

open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc (timeKernel)

def localized (h : ℝ) (κ : Kernel) (A : Mask) (U : Evol) : Evol :=
  fun t x y => rightTest h κ A y (fun z => leftTest h κ A x (fun w => U t w z))

def shortPair (C h τ : ℝ) (W : Evol) (x : Plane) :=
  ∀ t : ℝ, |t| ≤ τ →
    ‖W t x x * W (-t) x x‖ ≤ C*h^(-4:ℝ)*(1+(|t|+‖x-x‖)/h)^(-4:ℝ)

def longDecay (C h τ T : ℝ) (W : Evol) (x : Plane) :=
  ∀ t ∈ awayTimes τ T, ‖W t x x‖ ≤ C*h

def spectralTime (C h E : ℝ) (χ ω : ℝ → ℝ) (S : ℂ) (W : Evol) (x : Plane) :=
  ‖(χ E:ℂ)*S - timeKernel h ω W E x x‖ ≤ C*h

theorem evolution_mass {C h τ T : ℝ} {W : Evol} {x : Plane}
    (hc : 0 ≤ C) (ht : 0 ≤ T) (hh : 0 < h) (hs : h ≤ 1)
    (hadj : ∀ t, W (-t) x x = conj (W t x x))
    (hprop : (shortPair C h τ W x ∧ longDecay C h τ T W x) ∨ longDecay C h 0 T W x) :
    ∀ t ∈ Icc (-T) T, ‖W t x x‖ ≤ jointCap C T * diagMass h t := by
  intro t hu
  have hb := abs_le.mpr hu
  rcases hprop with ⟨hshort,hlong⟩|hall
  · rcases le_total |t| τ with hl|hl
    · exact rapid_diagonal (W:=fun u => W u x x) hh (joint_bounds hc).1.le (hadj t)
        (rapid4 hc hh (hshort t hl))
    exact (hlong t ⟨hl,hb⟩).trans (all_time hc ht hh hs hb)
  exact (hall t ⟨abs_nonneg _,hb⟩).trans (all_time hc ht hh hs hb)

def patchCap (C D T : ℝ) := Real.sqrt (smoothCap (jointCap C T) D C)

theorem one_patch {C h E τ T D : ℝ} {ω χ : ℝ → ℝ} {U : Evol} {S κ : Kernel}
    {x : Plane} {A : Mask} {w : RowFamily}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (ht : 0 ≤ T) (hh : 0 < h) (hs : h ≤ 1)
    (hω : ∀ t : ℝ, T ≤ |t| → ω t = 0) (hχ : χ E = 1)
    (hωb : ∀ t ∈ Icc (-T) T, |ω t| ≤ D)
    (hi : Integrable (rightRow h κ A.2 w x))
    (hS : ∀ y z, gram (w y) (w z) = ((4*Real.pi*h^2:ℝ):ℂ)*S y z)
    (hint : IntervalIntegrable (fun t => timeWeight h E ω t * localized h κ A U t x x)
      volume (-T) T)
    (hadj : ∀ t, localized h κ A U (-t) x x = conj (localized h κ A U t x x))
    (hstone : spectralTime C h E χ ω (twoSides h κ A x S) (localized h κ A U) x)
    (hprop : (shortPair C h τ (localized h κ A U) x ∧
      longDecay C h τ T (localized h κ A U) x) ∨
      longDecay C h 0 T (localized h κ A U) x) :
    ‖applyMask h κ A w x‖ ≤ patchCap C D T := by
  obtain ⟨R,hR,hr⟩ := cutoff_time hs ht hc hω hχ hstone
  have he := evolution_mass hc ht hh hs hadj hprop
  have hb := kernel_integral_bound hh ht (joint_bounds hc).1.le hd hint hωb he
  have hgram := gram_diag (localized_density hi hS)
  exact Real.le_sqrt_of_sq_le (diagonal_to_mass hh hs (sq_nonneg _) hc hb hr hR hgram)

#print axioms evolution_mass
#print axioms one_patch
end Helmholtz.Paper.SmoothRows
end
