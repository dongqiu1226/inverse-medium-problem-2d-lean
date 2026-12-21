import CoUniform

/- The upper bound in 4.2, the time remainder in 4.3 and the
rapid estimate in 4.4 are used with independent constants and
smallness thresholds. These are paper dependencies, not B inputs. -/
noncomputable section
open Set MeasureTheory Filter Metric
open scoped Topology ComplexConjugate
namespace Helmholtz.Paper.SmoothRows
open Helmholtz.Radial.Circle Helmholtz.Direct.Cut


variable {α : Type*}

def asymptotic (h : α → ℝ) (P : ℝ → α → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ near h (P C)

theorem shortPair.mono {C D h τ : ℝ} {W : Evol} {x : Plane}
    (hs : shortPair C h τ W x) (hh : 0 < h) (hl : C ≤ D) :
    shortPair D h τ W x := by
  intro t ht
  exact (hs t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity))

theorem longDecay.mono {C D h τ T : ℝ} {W : Evol} {x : Plane}
    (hs : longDecay C h τ T W x) (hh : 0 < h) (hl : C ≤ D) :
    longDecay D h τ T W x :=
  fun t ht => (hs t ht).trans (mul_le_mul_of_nonneg_right hl hh.le)

def branch (C h τ T : ℝ) (W : Evol) (x : Plane) :=
  (shortPair C h τ W x ∧ longDecay C h τ T W x) ∨ longDecay C h 0 T W x

theorem branch.mono {C D h τ T : ℝ} {W : Evol} {x : Plane}
    (hs : branch C h τ T W x) (hh : 0 < h) (hl : C ≤ D) :
    branch D h τ T W x := by
  rcases hs with ⟨hs,ht⟩|ha
  · exact Or.inl ⟨hs.mono hh hl,ht.mono hh hl⟩
  exact Or.inr (ha.mono hh hl)

theorem main_branch {h : α → ℝ} {τ T : ℝ} {W : α → Evol} {x : α → Plane}
    (hh : ∀ q, 0 < h q)
    (short : asymptotic h (fun C q => shortPair C (h q) τ (W q) (x q)))
    (long : asymptotic h (fun C q => longDecay C (h q) τ T (W q) (x q))) :
    asymptotic h (fun C q => branch C (h q) τ T (W q) (x q)) := by
  obtain ⟨C,hc,hc'⟩ := short
  obtain ⟨D,hd,hd'⟩ := long
  refine ⟨max C D,hc.trans (le_max_left _ _),(hc'.both hd').mono ?_⟩
  intro q hq
  exact Or.inl ⟨hq.1.mono (hh q) (le_max_left _ _),hq.2.mono (hh q) (le_max_right _ _)⟩

theorem exceptional_branch {h : α → ℝ} {τ T : ℝ} {W : α → Evol} {x : α → Plane}
    (hfull : asymptotic h (fun C q => longDecay C (h q) 0 T (W q) (x q))) :
    asymptotic h (fun C q => branch C (h q) τ T (W q) (x q)) := by
  obtain ⟨C,hc,he⟩ := hfull
  exact ⟨C,hc,he.mono (fun _ hq => Or.inr hq)⟩

theorem patch_uniform {h E : α → ℝ} {x : α → Plane} {w : α → RowFamily}
    {κ : Kernel} {S : α → Kernel} {U : α → Evol} {A : Mask}
    {χ ω : ℝ → ℝ} {D T τ : ℝ}
    (hh : ∀ q, 0 < h q) (hd : 0 ≤ D) (ht : 0 ≤ T)
    (hω : ∀ t : ℝ, T ≤ |t| → ω t = 0) (hχ : ∀ q, χ (E q) = 1)
    (hb : ∀ t ∈ Icc (-T) T, |ω t| ≤ D)
    (hi : ∀ q, Integrable (rightRow (h q) κ A.2 (w q) (x q)))
    (hj : ∀ q y z, gram (w q y) (w q z) = ((4*Real.pi*(h q)^2:ℝ):ℂ)*S q y z)
    (hint : ∀ q, IntervalIntegrable
      (fun t => timeWeight (h q) (E q) ω t * localized (h q) κ A (U q) t (x q) (x q))
      volume (-T) T)
    (hadj : ∀ q t, localized (h q) κ A (U q) (-t) (x q) (x q) =
      conj (localized (h q) κ A (U q) t (x q) (x q)))
    (h43 : asymptotic h (fun C q => spectralTime C (h q) (E q) χ ω
      (twoSides (h q) κ A (x q) (S q)) (localized (h q) κ A (U q)) (x q)))
    (h42_44 : asymptotic h (fun C q =>
      branch C (h q) τ T (localized (h q) κ A (U q)) (x q))) :
    boundedFamily h (fun q => ‖applyMask (h q) κ A (w q) (x q)‖) := by
  obtain ⟨F,hf,hf'⟩ := h43
  obtain ⟨C,hc,hc'⟩ := h42_44
  refine ⟨patchCap (max F C) D T,Real.sqrt_nonneg _,
    (((near.one h).both hf').both hc').mono ?_⟩
  rintro q ⟨⟨hs,hr⟩,hR⟩
  exact one_patch (hf.trans (le_max_left _ _)) hd ht (hh q) hs hω (hχ q) hb
    (hi q) (hj q) (hint q) (hadj q)
    ((show ‖_‖ ≤ F*h q from hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (hh q).le))
    (hR.mono (hh q) (le_max_right _ _))

#print axioms shortPair.mono
#print axioms longDecay.mono
#print axioms branch.mono
#print axioms main_branch
#print axioms exceptional_branch
#print axioms patch_uniform
end Helmholtz.Paper.SmoothRows
end
