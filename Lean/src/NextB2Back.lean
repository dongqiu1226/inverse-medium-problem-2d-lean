import NextB2Lift

/-! Construction of BackprojectionE for the actual incoming data
space. Its norm uses no prior regularity of the measured data. -/
noncomputable section
namespace Helmholtz.Simple.Upper.HalfOrder
open Helmholtz.Data Helmholtz.Interfaces Helmholtz.Interfaces.RayCompactness
open Helmholtz.Interfaces.RayForms
open Helmholtz.P1S5Symbol (Symbol)
open Helmholtz.P1S5Polar (Coeffs)
open Helmholtz.Simple.Upper.Incoming.Boundary (PolarInput)
open MeasureTheory Filter FourierTransform Set
set_option maxHeartbeats 2000000

variable {s : Survey} {S : Set Medium} {a : Medium} {g : Coeffs}
  {p f : SpectrumE} {C U D B R c : ℝ} {l : ℕ}

theorem positive_symbol (hp : Symbol p D) (hd : 0 ≤ D) (x z : Plane) :
    root x * ‖𝓕 p (x-z)‖ ≤ kernel D (x-z)*root z := by
  have hr := reach_pos (x-z)
  have hk := κ_pos
  have hz := root_pos z
  calc
    _ ≤ (κ*Real.sqrt (reach (x-z))*root z) * ‖𝓕 p (x-z)‖ :=
      mul_le_mul_of_nonneg_right (root_shift x z) (norm_nonneg _)
    _ ≤ (κ*Real.sqrt (reach (x-z))*root z) * ‖𝓕 p (x-z)‖*(κ*reach (x-z)) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le κ_le
        (le_add_of_nonneg_right (norm_nonneg _)))
    _ = (κ^2*(Real.sqrt (reach (x-z))*reach (x-z)*‖𝓕 p (x-z)‖))*root z := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (shift_bound hp hd _) (sq_nonneg κ)) hz.le).trans_eq
        (by unfold kernel;ring)

theorem positive_multiplier (hp : Symbol p D) (hd : 0 ≤ D)
    (hf : Integrable f) (h : MassE (𝓕 f) positiveE B) :
    MassE (𝓕 (fun x => f x*p x)) positiveE ((1+cost D)*B) := by
  have hm := (hat_cont (product_int hp hf)).measurable
  apply (positive_iff hm).mp
  have hk := (kernel_bounds hd).1
  have hq := (positive_iff h.meas).mpr h
  refine (hk.average hq).transfer (fun _ => by unfold rootMass;positivity)
    (weight_continuous.measurable.sqrt.mul hm.norm) ?_
  filter_upwards [average_exists hk hq] with x hx
  rw [average_swap,rootMass,ordinary_hat hp hd hf]
  change root x * ‖∫ z, 𝓕 p (x-z)*𝓕 f z‖ ≤ _
  rw [← Real.norm_of_nonneg (root_pos x).le,← norm_smul,← integral_smul]
  refine norm_integral_le_of_norm_le hx ?_
  filter_upwards with z
  rw [norm_smul,Real.norm_of_nonneg (root_pos x).le,norm_mul,← mul_assoc,
    rootMass,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (positive_symbol hp hd _ _) (norm_nonneg _)

def backCost (s : Survey) (U D : ℝ) := (1+cost D)*rayCost s U D

structure LocalGeometry (s : Survey) (a : Medium) (g : Coeffs) (R c B U D : ℝ) : Prop where
  polar : Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a
  radius : s.D ≤ R
  pos : 0 < c
  disk : g.OnDisk R c B
  full : FullIdentityE s a g
  kernel : SmoothKernel s g U
  symbols : Symbols s a D
  budget : 0 ≤ D

theorem raw_mass (hs : s.Valid S) (ha : a ∈ S) (h : LocalGeometry s a g R c B U D)
    (v : InData s.b) : MassE (𝓕 (rawBack s a v)) positiveE (backCost s U D*‖v‖) := by
  have hb := back_mass hs ha h.polar h.radius h.pos h.disk h.full h.kernel h.symbols h.budget v
  rw [backCost,mul_assoc]
  exact positive_multiplier h.symbols.outer h.budget (back_int h.polar v).ofReal hb

def makeBack (hs : s.Valid S) (ha : a ∈ S) (h : LocalGeometry s a g R c B U D)
    (hC : backCost s U D ≤ C) (e : EndpointE s C) (b : BoundsE l C)
    (W : WeightE s C) (hW : W.W = weightOut s a) :
    BackprojectionE s a C e (W.probe b) where
  spatial := liftBack h.polar
  integrable v := (product_int h.symbols.outer (back_int h.polar v).ofReal).congr
    (liftBack_ae h.polar v).symm
  identity v := by
    filter_upwards [liftBack_ae h.polar v] with x hx
    change liftBack h.polar v x = ((W.W x*angularE s a v x:ℝ):ℂ)
    rw [hx,hW,rawBack_eq]
  half v := by
    rw [funext (Real.fourier_congr_ae (liftBack_ae h.polar v))]
    exact positive_grow (raw_mass hs ha h v) (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

theorem geometry_family (s : Survey) (hs : SimpleFamily S) (hne : S.Nonempty)
    (hR : s.D ≤ R) (hc : 0 < c)
    (hg : ∀ a ∈ S, ∃ g : Coeffs, g.OnDisk R c B ∧ FullIdentityE s a g)
    (hp : ∀ a ∈ S, Helmholtz.Simple.Upper.Incoming.Boundary.PolarInput s a) :
    ∃ U D : ℝ, 0 ≤ D ∧ ∀ a ∈ S, ∃ g, LocalGeometry s a g R c B U D := by
  obtain ⟨c₀,H,B₀,hc₀,hH,hB,h⟩ := P1S5Prior.regular_prior hs hne
  obtain ⟨D,hD,hd⟩ := uniform_symbols s hc₀ hH hB
  obtain ⟨U,_,hu⟩ := uniform_kernel s hR hc B
  refine ⟨U,D,hD,?_⟩
  intro a ha
  obtain ⟨g,hg₁,hg₂⟩ := hg a ha
  exact ⟨g,hp a ha,hR,hc,hg₁,hg₂,hu g hg₁,hd a (h a ha),hD⟩

end Helmholtz.Simple.Upper.HalfOrder
end
