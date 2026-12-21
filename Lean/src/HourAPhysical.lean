import HourAEntry

/-!
The two regularity regimes use the same pair of physical cut resolvents.
For each short patch the measurement is the mixed Gram operator, with the
two rows replaced in the same order as in the kernel identity.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Elliptic
open Set MeasureTheory LongChain Causal
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.HourD (Operators PhysicalCuts BoundedCuts BandGains ClassicalFacts
  positive_rows circle_basis physical_perturbation two_inputs)
open Helmholtz.Data (Medium)
open Helmholtz.Nontrapping.PhysicalPrior (Sobolev)
open Helmholtz.Paper.SmoothRows (smoothAt)
open Helmholtz.WaveWindow.Control (Eligible)
open Helmholtz.Concentration.Virial (Coefficient)
open scoped Real

variable {a b h S K k₀ C d P A B J E ε τ R U : ℝ}
  {D : Operators} {H : Radial.Profile} {G : Set (Plane → ℝ)}
  {μ : Measure Plane} [IsProbabilityMeasure μ] {p : MediumPair}
  {n : ℕ} {T F V W : Op} {L : Fin n → Op}
  {u : Shape} {f : FilterChoice (turn*ε)} {Ω : Set Plane}

structure PairBand (D : Operators) (μ : Measure Plane) (p : MediumPair)
    (G : Set (Plane → ℝ)) (S K k₀ d a b h C : ℝ) : Prop where
  cuts : PhysicalCuts D G S
  bounded : BoundedCuts D G S k₀ K
  eligible : ∀ m ∈ G, Eligible d m
  support : ∀ᵐ y ∂μ, ‖y‖ ≤ 1
  disk : 2 < S
  low : 0 < d
  lo : 0 < a
  hi : a ≤ b
  threshold : k₀ ≤ a/h
  pos : 0 < h
  small : h ≤ 1
  left : p.1.n ∈ G
  right : p.2.n ∈ G
  first : smoothAt μ p.1.n h ∈ G
  second : smoothAt μ p.2.n h ∈ G
  rows : BandGains D p.1.n (smoothAt μ p.1.n h) a b h 2 C
  rows' : BandGains D p.2.n (smoothAt μ p.2.n h) a b h 2 C

structure Reading (D : Operators) (μ : Measure Plane) (p : MediumPair)
    (Q W : Op) (a b h P B : ℝ) extends GramBranch Q W a b h where
  test : ‖M‖ ≤ 4*π*h*P
  energy : ∀ E ∈ Icc (a^2) (b^2), |χ E| ≤ B
  first : s = D.r (smoothAt μ p.1.n h)
  second : t = D.r (smoothAt μ p.2.n h)

variable (z : PatchSlice T F V W L h J)

include z in
theorem sobolev_slice
    (c : ClassicalFacts H) (e : PairBand D μ p G S K k₀ d a b h C)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hp : 0 ≤ P) (hb : 0 ≤ B)
    (hr : 0 ≤ R) (h₁ : Sobolev (5/2) R p.1) (h₂ : Sobolev (5/2) R p.2)
    (hx : ∀ x, |p.1.n x| ≤ E) (hy : ∀ x, |p.2.n x| ≤ E)
    (ha : 0 ≤ A) (hs : SplitCost A)
    (hJ : measuredCost P a b B (2*replCost A K b C (3*R)) ≤ J)
    (r : ∀ j, Reading D μ p (z.full j) W a b h P B) :
    z.Measured (rawError D p) a b := by
  obtain ⟨basis,he⟩ := circle_basis
  have hx' := physical_perturbation e.support hr e.pos h₁ hx
  have hy' := physical_perturbation e.support hr e.pos h₂ hy
  have hi := two_inputs e.cuts e.bounded e.eligible e.left e.first e.right e.second
    e.lo e.pos e.threshold (by norm_num : (3:ℝ)/2 ≤ 2) e.disk hx' hy' e.rows e.rows'
  have hS : 3/2 < S := lt_trans (by norm_num) e.disk
  have hl := positive_rows c e.low hS e.cuts e.left (e.eligible _ e.left)
  have ht := positive_rows c e.low hS e.cuts e.right (e.eligible _ e.right)
  intro j v hv
  refine (r j).toGramBranch.sobolev e.lo e.hi e.pos e.small hs ha hb hp hc hk
    (by positivity : 0 ≤ 3*R) he (by norm_num : (5:ℝ)/4 ≤ 2)
    (r j).test (r j).energy (field_continuous hl ht hv) hJ hv ?_
  rw [(r j).first, (r j).second]
  exact hi

include z in
theorem c11_slice
    (c : ClassicalFacts H) (e : PairBand D μ p G S K k₀ d a b h C)
    (he : 0 < ε) (ha : 0 ≤ A) (hf : u.Compatible (turn*ε) f) (hΩ : IsCompact Ω)
    (hc : 1 ≤ C) (hK : K*b ≤ C) (hb : 0 ≤ B) (hp : 0 ≤ P) (ht : radius h ≤ 1/2)
    (hx : Coefficient p.1.n U) (hy : Coefficient p.2.n U)
    (hfc : f.cost U ≤ C) (hraw : rawCost U ≤ A) (hε : (turn*ε)^(-1/4:ℝ) ≤ C)
    (hJ : correctedCost P a b B C τ A Ω ≤ J)
    (r : ∀ j, Reading D μ p (z.full j) W a b h P B)
    (left : ∀ j, Arm D μ u f false p.1.n p.2.n τ h A C Ω (r j).χ (r j).M)
    (right : ∀ j, Arm D μ u f true p.2.n p.1.n τ h A C Ω (r j).χ (r j).M) :
    z.Measured (rawError D p) a b := by
  intro j v hv
  have cost := Causal.c11 (r j).toGramBranch c e.low e.disk e.cuts e.bounded
    e.eligible e.left e.right e.first e.second he e.pos e.small ha hf e.lo e.hi hΩ
    e.threshold hc hK hb hp e.rows e.rows' e.support ht hx
    (fun x h => p.1.exterior x h.le) hy (fun x h => p.2.exterior x h.le)
    hfc hraw hε (r j).test (r j).energy (r j).first (r j).second (left j) (right j) hv
  exact cost.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJ (Real.sqrt_nonneg _))
    (add_nonneg (window_nonneg _ _ _ _) ((norm_nonneg _).trans (qMass_norm v hv.1))))

end Helmholtz.Nontrapping.ShellGain.Elliptic
end
