import HourABlock
import ShellTail
import Helmholtz.P1Quarter

/-!
Proposition 4.1. Apply the indexed escape graph to a single test kept
fixed through the entire iteration. The long branch only needs spatial
decay before insertion of the Fourier cutoffs. The order h commutator
is charged once at each scale and is never treated as rapidly decaying.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain
open MeasureTheory Set FourierTransform LongChain
open Helmholtz2D.FiniteIteration
open EscapeGraph hiding enclose_windows
open scoped ContDiff

theorem physical_inverse : InverseL1 physicalFrame := by
  intro u hi
  have he := Helmholtz.P1Quarter.inverse_rep (𝓕 u) hi
  rw [fourierInv_fourier_eq] at he
  filter_upwards [he] with x hx
  rw [hx,Real.fourierInv_eq',inverseIntegral]
  apply integral_congr_ae
  filter_upwards with ξ
  simp only [posPhase,smul_eq_mul,real_inner_comm ξ x] <;> rfl

theorem physical_dilation : PlaneDilation := by
  intro h hh u
  have hd := Measure.integral_comp_smul_of_nonneg (volume : Measure Plane) u h (hR := hh.le)
  rw [show Module.finrank ℝ Plane = 2 from finrank_euclideanSpace_fin,
    Complex.real_smul,Complex.ofReal_inv] at hd
  exact hd

/-- The remaining estimates on a patch prior to elimination. -/
def PatchEquation {I : Type*} (T P : ℝ → Op) (R : I → ℝ → Op)
    (ev : I → Signal → ℝ → ℝ) (a b C d : ℝ) : Prop :=
  (∀ i h, 0 < h → h < d → ‖R i h‖ ≤ C ∧ ‖R i h - (R i h).comp (P h)‖ ≤ C*h) ∧
    ∀ i v, realTest v → ∀ h : ℝ, 0 < h → h < d → ∃ G E : Signal,
      T h v = G - R i h v + E ∧
      ‖G‖ ≤ C * Real.sqrt h * (window (ev i v) a b h + qNorm v) ∧
      ‖E‖ ≤ C * h ^ (3/4:ℝ) * ‖v‖

variable {I κ : Type*} [PseudoMetricSpace κ]

theorem auxiliary_from_graph
    (code : I → κ) (G : Set (Triple κ)) (hk : IsCompact G)
    (w : κ → Plane → ℝ) (hw : Continuous (Function.uncurry w))
    {l r γ : ℝ} (hγ : 0 < γ)
    (bounds : ∀ i x, w i x ∈ Icc l r) (rise : ∀ p ∈ G, 4*γ ≤ gain w p)
    {T P : ℝ → Op} {R : I → ℝ → Op} {ev : I → Signal → ℝ → ℝ}
    {ℓ : ℝ → ℂ} {φ : Plane → ℂ}
    (hT : SymbolOf T (fun ξ => ℓ ‖ξ‖)) (hℓ : AnnularShell ℓ)
    (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ) (hφ₀ : (0:Plane) ∉ tsupport φ)
    (hP : SymbolOf P φ)
    {a b C d : ℝ} (ha : 0 < a) (hab : a < b) (hc : 0 ≤ C) (hd : 0 < d)
    (eqn : PatchEquation T P R ev a b C d)
    (off : IndexedOffGraph (q := 1) code G (fun i h _ => R i h)) :
    ∃ A B H d₀ : ℝ, 0 < A ∧ A < B ∧ 0 < H ∧ 0 < d₀ ∧
      Auxiliary T (fun _ v => realTest v) qNorm ev A B H d₀ := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((r-l)/γ)
  have gap := (div_lt_iff₀ hγ).mp hL
  obtain ⟨q,σ,ψ,Q,D,J,hJ,hσ,hQ,_,hψ,split⟩ :=
    construct_shell physicalFrame φ hφ hφk hφ₀
      (show Acts physicalFrame T (fun ξ => ℓ ‖ξ‖) from hT)
      (fun ξ hξ => hℓ.2.2.1 _ hξ)
  have hsplit (h : ℝ) (hh : 0 < h) (v : Signal) :
      P h v = ∑ j, D j h (T (σ j*h) v) := by
    rw [acts_unique (show Acts physicalFrame P φ from hP) hQ hh]
    exact split h hh v
  obtain ⟨W,hW,wt⟩ := plane_tail
  have hloc : OffDiagonal D := by
    refine local_of_profiles ?_ hW wt
    intro j
    obtain ⟨h₁,h₂,_,h₃,_⟩ := hψ j
    exact profile_from_symbol physical_inverse physical_dilation h₁ h₂ h₃
  have hD (j : Fin q) (h : ℝ) : ‖D j h‖ ≤ J := (hψ j).2.2.2.2 h
  have hR (i : I) (h : ℝ) (hh : 0 < h) (hs : h < d) : ‖R i h‖ ≤ C :=
    (eqn.1 i h hh hs).1
  let A := fun (p : I × Signal) h j => (R p.1 h).comp (D j h)
  let u := fun (p : I × Signal) h => T h p.2
  let g := fun (p : I × Signal) h => u p h + R p.1 h (P h p.2)
  have hsep : IndexedOffGraph (fun p : I × Signal => code p.1) G A := by
    have ht := cutoff_indexed code G R D hd hc hJ.le hR hD (reach_all_indexed off) hloc
    intro δ hδ M hM
    obtain ⟨c,d',hc',hd',hm⟩ := ht δ hδ M hM
    exact ⟨c,d',hc',hd',fun p => hm p.1⟩
  obtain ⟨M,hM,solve⟩ := from_indexed_graph (fun p : I × Signal => code p.1) σ hσ
    A u g G hk w hw hγ (mul_nonneg hc hJ.le) hd bounds gap rise
    (fun p h hh _ => shell_recurrence σ T P D hsplit (R p.1 h) hh p.2)
    (fun p h hh hs j => ((R p.1 h).opNorm_comp_le (D j h)).trans
      (mul_le_mul (hR p.1 h hh hs) (hD j h) (norm_nonneg _) hc)) hsep
  obtain ⟨N,h₀,hN,hh₀,hit⟩ := solve (1/2) (by norm_num)
  obtain ⟨a',b',D₀,ha',hab',hD₀,enc⟩ := Helmholtz.Nontrapping.enclose_windows σ hσ L ha hab
  obtain ⟨D₁,hD₁,small⟩ := shrink_scales σ hσ L (by positivity : 0 < min d 1)
  let cost := (2*C)*Real.sqrt D₀*(Real.sqrt D₀+2)
  have hc' : 0 ≤ cost := by unfold cost; positivity
  let S := scales σ L
  refine ⟨a',b',M*(S.card:ℝ)*cost+N,min h₀ (min d 1/D₁),ha',hab',by positivity,by positivity,?_⟩
  intro i v hadm h hh ht hi
  obtain ⟨hs₀,hs₁⟩ := lt_min_iff.mp ht
  obtain ⟨s₀,hs,_,bound⟩ := hit (i,v) h hh hs₀
  have hv := qMass_norm v hadm.1
  have hv' := (norm_nonneg _).trans hv
  let Z := Real.sqrt h * (window (ev i v) a' b' h + qNorm v)
  have hsum : (∑ s ∈ S, ‖g (i,v) (s*h)‖) ≤ (S.card:ℝ) * (cost*Z) := by
    calc
      _ ≤ ∑ _s ∈ S, cost*Z := by
        refine Finset.sum_le_sum ?_
        intro s hs'
        obtain ⟨hp,hsmall,_⟩ := small h hh hs₁ s hs'
        obtain ⟨hdom,hone⟩ := lt_min_iff.mp hsmall
        obtain ⟨G',E,heq,hg,he⟩ := eqn.2 i v hadm _ hp hdom
        obtain ⟨hsD,hlo,hhi⟩ := enc s hs'
        exact forcing_bound (by positivity : 0 ≤ 2*C) hv' hh (scales_pos σ hσ L s hs')
          hsD hone.le hlo hhi hi (corrected_forcing (R i (s*h)) (P (s*h)) _ v G' E hp
            hone.le hc (window_nonneg _ _ _ _) hv heq hg he (eqn.1 i _ hp hdom).2)
      _ = _ := by simp
  have hu : ‖u (i,v) (s₀*h)‖ ≤ window (ev i v) a' b' h + qNorm v := by
    have hbound := symbol_bound hT zero_le_one (fun ξ => hℓ.2.1 ‖ξ‖)
      (mul_pos (scales_pos σ hσ L s₀ hs) hh)
    refine ((T (s₀*h)).le_opNorm v).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _) hbound).trans
      (hv.trans (le_add_of_nonneg_left (window_nonneg _ _ _ _)))
  rw [← Real.sqrt_eq_rpow] at bound
  refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum hM.le)
    (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ N*Real.sqrt h))).trans_eq ?_)
  unfold Z
  ring

end Helmholtz.Nontrapping.ShellGain
end
