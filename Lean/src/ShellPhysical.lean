import ShellConvolution
import ShellObservation

/-!
Proposition 4.1. Class C conditional application of the physical
annulus decomposition and ordered elimination. α and β denote the
two powers in the dual measurement estimate and the local residual.
They are real exponents. They have not been specialized to the
manuscript values. See Round4Shell.md for the outstanding inputs.
-/
noncomputable section
namespace Helmholtz.Nontrapping.EscapeGraph

open Set MeasureTheory Helmholtz2D.FiniteIteration
open scoped ContDiff

variable {ι : Type*} [PseudoMetricSpace ι] {q : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A single vector-valued identity, valid at every scale. This is
used before estimating any piece of the long branch. -/
theorem shell_recurrence (σ : Fin q → ℝ)
    (U P : ℝ → L2Op) (D : Fin q → ℝ → L2Op)
    (split : ∀ h : ℝ, 0 < h → ∀ f : Signal,
      P h f = ∑ j, D j h (U (σ j*h) f))
    (T : L2Op) {h : ℝ} (hh : 0 < h) (f : Signal) :
    U h f = (U h f + T (P h f)) - ∑ j, (T.comp (D j h)) (U (σ j*h) f) := by
  rw [split h hh f,map_sum]
  simp only [ContinuousLinearMap.comp_apply,add_sub_cancel_right]

theorem uniform_indexed_shell {I : Type*} {κ : Type*} [PseudoMetricSpace κ]
    (code : I → κ) {steps : ℕ}
    (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (U P : ℝ → L2Op) (D : Fin q → ℝ → L2Op) (L : I → ℝ → L2Op)
    (split : ∀ h : ℝ, 0 < h → ∀ f : Signal,
      P h f = ∑ j, D j h (U (σ j*h) f))
    (G : Set (Triple κ)) (hk : IsCompact G)
    (v : κ → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {l r γ B d K H a b α β : ℝ}
    (hγ : 0 < γ) (gap : r-l < (steps:ℝ)*γ) (hb : 0 ≤ B) (hd : 0 < d) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (ha : 0 < a) (hab : a < b)
    (bounds : ∀ i x, v i x ∈ Icc l r) (rise : ∀ p ∈ G, 4*γ ≤ gain v p)
    (hL : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hD : ∀ j h, ‖D j h‖ ≤ K)
    (hU : ∀ h : ℝ, 0 < h → ‖U h‖ ≤ K)
    (hoff : IndexedOffGraph (q := q) code G (fun i h _ => L i h)) (hloc : OffDiagonal D)
    (f : I → Signal) (V : I → ℝ)
    (R : I → ℝ → Signal) (e : I → ℝ → ℝ) (y : I → ℝ → E)
    (z : I → ℝ → Signal → ℝ → E)
    (hn : ∀ i, 0 ≤ V i)
    (hi : ∀ i, ∀ A A' : ℝ, 0 < A → IntegrableOn (fun k => e i k^2) (Icc A A'))
    (hy : ∀ i k, 0 < k → ‖y i k‖ ≤ |e i k|)
    (hr : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ H*h^β * V i)
    (test : ∀ i h, 0 < h → h < d → ∀ w : Signal,
      IntegrableOn (fun k => ‖z i h w k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z i h w k‖^2) ≤ (H*h^α*‖w‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z i h w k) (y i k)) (Icc (a/h) (b/h)) ∧
      inner ℂ w (U h (f i) + L i h (P h (f i)) - R i h) =
        ∫ k in Icc (a/h) (b/h), inner ℂ (z i h w k) (y i k)) :
    ∃ A B' C : ℝ, 0 < A ∧ A < B' ∧ 0 < C ∧
      ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖U h (f i)‖ ≤ C * (h^α * band (e i) A B' h + h^β * V i) +
          C' * h^M * ‖f i‖ := by
  let u := fun i h => U h (f i)
  let g := fun i h => U h (f i) + L i h (P h (f i))
  let T := fun i h j => (L i h).comp (D j h)
  have hT (i : I) (h : ℝ) (hh : 0 < h) (hs : h < d) (j : Fin q) :
      ‖T i h j‖ ≤ B*K := by
    refine ((L i h).opNorm_comp_le (D j h)).trans ?_
    exact mul_le_mul (hL i h hh hs) (hD j h) (norm_nonneg _) hb
  have hsep : IndexedOffGraph code G T := cutoff_indexed code G L D hd hb hK hL hD hoff hloc
  have heq (i : I) (h : ℝ) (hh : 0 < h) (_ : h < d) :
      u i h = g i h - ∑ j, T i h j (u i (σ j*h)) :=
    shell_recurrence σ U P D split (L i h) hh (f i)
  obtain ⟨F,hF,solve⟩ := from_indexed_graph code σ hσ T u g G hk v hv
    hγ (mul_nonneg hb hK) hd bounds gap rise heq hT hsep
  let s := scales σ steps
  obtain ⟨W,hW,shrink⟩ := shrink_scales σ hσ steps hd
  have sc (t : ℝ) (ht : t ∈ s) : 0 < t := by
    have hp := div_pos hd hW
    have hh : 0 < d/W/2 := by positivity
    have hsp := (shrink _ hh (by linarith only [hp]) t ht).1
    exact pos_of_mul_pos_left hsp hh.le
  obtain ⟨A,B',hA,hAB,incl⟩ := enclose_windows s sc ha hab
  let X := ∑ t ∈ s, H*t^α
  let Y := ∑ t ∈ s, H*t^β
  have hX : 0 ≤ X := Finset.sum_nonneg fun t ht =>
    mul_nonneg hH (Real.rpow_nonneg (sc t ht).le _)
  have hY : 0 ≤ Y := Finset.sum_nonneg fun t ht =>
    mul_nonneg hH (Real.rpow_nonneg (sc t ht).le _)
  refine ⟨A,B',F*(X+Y+1),hA,hAB,by positivity,?_⟩
  intro M hm
  obtain ⟨J,ρ,hJ,hρ,hsolve⟩ := solve M hm
  refine ⟨J*K+1,min ρ (d/W),by positivity,by positivity,?_⟩
  intro i h hh hs
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  obtain ⟨t,ht,_,hsol⟩ := hsolve i h hh hs₁
  have local_bd (k : ℝ) (hk₀ : 0 < k) (hk' : k < d) :
      ‖g i k‖ ≤ H*k^α * band (e i) a b k + H*k^β * V i := by
    refine observation_error (by positivity : 0 ≤ H*k^α) (hr i k hk₀ hk')
      (hi i _ _ (div_pos ha hk₀)) ?_ (test i k hk₀ hk')
    exact fun x hx => hy i x ((div_pos ha hk₀).trans_le hx.1)
  have hsum := sum_windows (α := α) (β := β) (u := g i) sc hh hH (hn i)
    (hi i (A/h) (B'/h) (div_pos hA hh)) (fun z hz => incl z hz h hh)
    (fun r hr' => local_bd _ (shrink h hh hs₂ r hr').1 (shrink h hh hs₂ r hr').2.1)

  have htv : ‖u i (t*h)‖ ≤ K * ‖f i‖ :=
    ((U (t*h)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hU _ (mul_pos (sc t ht) hh)) (norm_nonneg _))
  let p := h^α * band (e i) A B' h
  let r' := h^β * V i
  have hp : 0 ≤ p := mul_nonneg (Real.rpow_nonneg hh.le _) (band_nonneg _ _ _ _)
  have hr' : 0 ≤ r' := mul_nonneg (Real.rpow_nonneg hh.le _) (hn i)
  refine hsol.trans (add_le_add ?_ ?_)
  · calc
      _ ≤ F*(X*p+Y*r') := mul_le_mul_of_nonneg_left hsum hF.le
      _ ≤ F*((X+Y+1)*p+(X+Y+1)*r') := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hF.le
        · exact mul_le_mul_of_nonneg_right (by linarith only [hY]) hp
        · exact mul_le_mul_of_nonneg_right (by linarith only [hX]) hr'
      _ = F*(X+Y+1)*(p+r') := by ring
  · calc
      _ ≤ J*h^M * (K * ‖f i‖) := mul_le_mul_of_nonneg_left htv (by positivity)
      _ = J*K*h^M*‖f i‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (by positivity)) (norm_nonneg _)


theorem uniform_shell (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (U P : ℝ → L2Op) (D : Fin q → ℝ → L2Op) (L : ι → ℝ → L2Op)
    (split : ∀ h : ℝ, 0 < h → ∀ f : Signal,
      P h f = ∑ j, D j h (U (σ j*h) f))
    (G : Set (Triple ι)) (hk : IsCompact G)
    (v : ι → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {l r τ c B d K H a b α β : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 < d) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (ha : 0 < a) (hab : a < b)
    (bounds : ∀ i x, v i x ∈ Icc l r) (traces : ∀ p ∈ G, ConformalTrace v τ c p)
    (hL : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hD : ∀ j h, ‖D j h‖ ≤ K)
    (hU : ∀ h : ℝ, 0 < h → ‖U h‖ ≤ K)
    (hoff : OffGraph (q := q) G (fun i h _ => L i h)) (hloc : OffDiagonal D)
    (f : ι → Signal) (V : ι → ℝ)
    (R : ι → ℝ → Signal) (e : ι → ℝ → ℝ) (y : ι → ℝ → E)
    (z : ι → ℝ → Signal → ℝ → E)
    (hn : ∀ i, 0 ≤ V i)
    (hi : ∀ i, ∀ A A' : ℝ, 0 < A → IntegrableOn (fun k => e i k^2) (Icc A A'))
    (hy : ∀ i k, 0 < k → ‖y i k‖ ≤ |e i k|)
    (hr : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ H*h^β * V i)
    (test : ∀ i h, 0 < h → h < d → ∀ w : Signal,
      IntegrableOn (fun k => ‖z i h w k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z i h w k‖^2) ≤ (H*h^α*‖w‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z i h w k) (y i k)) (Icc (a/h) (b/h)) ∧
      inner ℂ w (U h (f i) + L i h (P h (f i)) - R i h) =
        ∫ k in Icc (a/h) (b/h), inner ℂ (z i h w k) (y i k)) :
    ∃ A B' C : ℝ, 0 < A ∧ A < B' ∧ 0 < C ∧
      ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖U h (f i)‖ ≤ C * (h^α * band (e i) A B' h + h^β * V i) +
          C' * h^M * ‖f i‖ := by
  obtain ⟨steps,γ,_,hγ,gap,rise⟩ := order_from_traces (a := l) (b := r) G v hτ hc traces
  exact uniform_indexed_shell id σ hσ U P D L split G hk v hv hγ gap hb hd hK hH ha hab
    bounds rise hL hD hU hoff hloc f V R e y z hn hi hy hr test

theorem acts_unique {Φ : Frame} {m : Plane → ℂ} {P Q : ℝ → L2Op}
    (hp : Acts Φ P m) (hq : Acts Φ Q m) {h : ℝ} (hh : 0 < h) :
    P h = Q h := by
  ext f : 1
  apply Φ.injective
  apply Lp.ext
  filter_upwards [hp h hh f, hq h hh f] with ξ hP hQ using hP.trans hQ.symm

theorem reach_all_indexed {I : Type*} {κ : Type*} [PseudoMetricSpace κ]
    {code : I → κ} {G : Set (Triple κ)} {L : I → ℝ → L2Op}
    (h : IndexedOffGraph (q := 1) code G (fun i t _ => L i t)) :
    IndexedOffGraph (q := q) code G (fun i t _ => L i t) := by
  intro δ hδ M hm
  obtain ⟨C,d,hc,hd,est⟩ := h δ hδ M hm
  exact ⟨C,d,hc,hd,fun i t ht hs _ => est i t ht hs 0⟩

theorem reach_all_branches {G : Set (Triple ι)} {L : ι → ℝ → L2Op}
    (h : OffGraph (q := 1) G (fun i t _ => L i t)) :
    OffGraph (q := q) G (fun i t _ => L i t) := by
  exact reach_all_indexed h

/-- Independent Fourier input. The profile represents a fixed,
scale-independent function on the plane. Its convolution formula and
its polynomial decay are not supplied by the support geometry alone. -/
def KernelProfile (D : ℝ → L2Op) : Prop :=
  ∃ b : Plane → ℂ, Continuous b ∧
    (∀ h, 0 < h → integralRep (D h) (convolutionKernel b h)) ∧
    ∀ P : ℝ, 0 < P → ∃ C : ℝ, 0 < C ∧ ∀ z, ‖z‖^P * ‖b z‖ ≤ C * radialTail ‖z‖

theorem local_of_profiles {D : Fin q → ℝ → L2Op} (hp : ∀ j, KernelProfile (D j))
    {W : ℝ} (hw : 0 < W)
    (wt : ∀ x : Plane, Integrable (fun y => radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W) :
    OffDiagonal D := by
  classical
  unfold KernelProfile at hp
  choose b hb hrep hdec using hp
  refine convolution_local b hb ?_ hrep hw wt
  intro P hP
  choose C hc hz using fun j => hdec j P hP
  have hs : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hc j).le
  refine ⟨(∑ j, C j)+1,by positivity,?_⟩
  intro j z
  refine (hz j z).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact (Finset.single_le_sum (f := C) (fun i _ => (hc i).le)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_right zero_le_one)
  · unfold radialTail
    positivity


/-- Closure of the annular localization and elimination steps. The
measured operator and the original P and U are retained. The family
of multiplier pieces, their norms, scales, common integration interval
and the elimination length are all obtained in the proof. -/
theorem physical_indexed_shell {I : Type*} {κ : Type*} [PseudoMetricSpace κ]
    (code : I → κ) {steps : ℕ}
    (U P : ℝ → L2Op) (L : I → ℝ → L2Op)
    {φ ℓ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ)
    (hφ₀ : (0 : Plane) ∉ tsupport φ)
    (hp : Acts physicalFrame P φ) (hu : Acts physicalFrame U ℓ)
    (hℓ : ∀ ξ, ‖ξ‖ ∈ Icc (1:ℝ) 2 → ℓ ξ = 1)
    (profile : ∀ ψ : Plane → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ tsupport φ → ∀ D : ℝ → L2Op,
      Acts physicalFrame D ψ → KernelProfile D)
    {W : ℝ} (hw : 0 < W)
    (wt : ∀ x : Plane, Integrable (fun y => radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W)
    (G : Set (Triple κ)) (hk : IsCompact G)
    (v : κ → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {l r γ B d K H a b α β : ℝ}
    (hγ : 0 < γ) (gap : r-l < (steps:ℝ)*γ) (hb : 0 ≤ B) (hd : 0 < d) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (ha : 0 < a) (hab : a < b)
    (bounds : ∀ i x, v i x ∈ Icc l r) (rise : ∀ p ∈ G, 4*γ ≤ gain v p)
    (hL : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hU : ∀ h : ℝ, 0 < h → ‖U h‖ ≤ K)
    (hoff : IndexedOffGraph (q := 1) code G (fun i h _ => L i h))
    (f : I → Signal) (V : I → ℝ)
    (R : I → ℝ → Signal) (e : I → ℝ → ℝ) (y : I → ℝ → E)
    (z : I → ℝ → Signal → ℝ → E)
    (hn : ∀ i, 0 ≤ V i)
    (hi : ∀ i, ∀ A A' : ℝ, 0 < A → IntegrableOn (fun k => e i k^2) (Icc A A'))
    (hy : ∀ i k, 0 < k → ‖y i k‖ ≤ |e i k|)
    (hr : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ H*h^β * V i)
    (test : ∀ i h, 0 < h → h < d → ∀ w : Signal,
      IntegrableOn (fun k => ‖z i h w k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z i h w k‖^2) ≤ (H*h^α*‖w‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z i h w k) (y i k)) (Icc (a/h) (b/h)) ∧
      inner ℂ w (U h (f i) + L i h (P h (f i)) - R i h) =
        ∫ k in Icc (a/h) (b/h), inner ℂ (z i h w k) (y i k)) :
    ∃ A B' C : ℝ, 0 < A ∧ A < B' ∧ 0 < C ∧
      ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖U h (f i)‖ ≤ C * (h^α * band (e i) A B' h + h^β * V i) +
          C' * h^M * ‖f i‖ := by
  obtain ⟨n,σ,ψ,Q,D,J,hJ,hσ,hq,_,hψ,eqn⟩ := construct_shell physicalFrame
    φ hφ hφk hφ₀ hu hℓ
  have hsplit (h : ℝ) (hh : 0 < h) (u : Signal) :
      P h u = ∑ j, D j h (U (σ j*h) u) := by
    rw [acts_unique hp hq hh]
    exact eqn h hh u
  have loc : OffDiagonal D := by
    refine local_of_profiles ?_ hw wt
    intro j
    obtain ⟨h1,h2,h3,h4,_⟩ := hψ j
    exact profile (ψ j) h1 h2 (fun x hx => (h3 hx).1) (D j) h4
  have bd (j : Fin n) (h : ℝ) : ‖D j h‖ ≤ K+J :=
    ((hψ j).2.2.2.2 h).trans (le_add_of_nonneg_left hK)
  exact uniform_indexed_shell code σ hσ U P D L hsplit G hk v hv hγ gap hb hd
    (add_nonneg hK hJ.le) hH ha hab bounds rise hL bd
    (fun h hh => (hU h hh).trans (le_add_of_nonneg_right hJ.le))
    (reach_all_indexed hoff) loc f V R e y z hn hi hy hr test

theorem physical_shell
    (U P : ℝ → L2Op) (L : ι → ℝ → L2Op)
    {φ ℓ : Plane → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφk : HasCompactSupport φ)
    (hφ₀ : (0 : Plane) ∉ tsupport φ)
    (hp : Acts physicalFrame P φ) (hu : Acts physicalFrame U ℓ)
    (hℓ : ∀ ξ, ‖ξ‖ ∈ Icc (1:ℝ) 2 → ℓ ξ = 1)
    (profile : ∀ ψ : Plane → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ tsupport φ → ∀ D : ℝ → L2Op,
      Acts physicalFrame D ψ → KernelProfile D)
    {W : ℝ} (hw : 0 < W)
    (wt : ∀ x : Plane, Integrable (fun y => radialTail (dist x y)) ∧
      (∫ y, radialTail (dist x y)) ≤ W)
    (G : Set (Triple ι)) (hk : IsCompact G)
    (v : ι → Plane → ℝ) (hv : Continuous (Function.uncurry v))
    {l r τ c B d K H a b α β : ℝ}
    (hτ : 0 < τ) (hc : 0 < c) (hb : 0 ≤ B) (hd : 0 < d) (hK : 0 ≤ K)
    (hH : 0 ≤ H) (ha : 0 < a) (hab : a < b)
    (bounds : ∀ i x, v i x ∈ Icc l r) (traces : ∀ p ∈ G, ConformalTrace v τ c p)
    (hL : ∀ i h, 0 < h → h < d → ‖L i h‖ ≤ B)
    (hU : ∀ h : ℝ, 0 < h → ‖U h‖ ≤ K)
    (hoff : OffGraph (q := 1) G (fun i h _ => L i h))
    (f : ι → Signal) (V : ι → ℝ)
    (R : ι → ℝ → Signal) (e : ι → ℝ → ℝ) (y : ι → ℝ → E)
    (z : ι → ℝ → Signal → ℝ → E)
    (hn : ∀ i, 0 ≤ V i)
    (hi : ∀ i, ∀ A A' : ℝ, 0 < A → IntegrableOn (fun k => e i k^2) (Icc A A'))
    (hy : ∀ i k, 0 < k → ‖y i k‖ ≤ |e i k|)
    (hr : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ H*h^β * V i)
    (test : ∀ i h, 0 < h → h < d → ∀ w : Signal,
      IntegrableOn (fun k => ‖z i h w k‖^2) (Icc (a/h) (b/h)) ∧
      (∫ k in Icc (a/h) (b/h), ‖z i h w k‖^2) ≤ (H*h^α*‖w‖)^2 ∧
      IntegrableOn (fun k => inner ℂ (z i h w k) (y i k)) (Icc (a/h) (b/h)) ∧
      inner ℂ w (U h (f i) + L i h (P h (f i)) - R i h) =
        ∫ k in Icc (a/h) (b/h), inner ℂ (z i h w k) (y i k)) :
    ∃ A B' C : ℝ, 0 < A ∧ A < B' ∧ 0 < C ∧
      ∀ M : ℝ, 0 < M → ∃ C' h₀ : ℝ, 0 < C' ∧ 0 < h₀ ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < h₀ →
        ‖U h (f i)‖ ≤ C * (h^α * band (e i) A B' h + h^β * V i) +
          C' * h^M * ‖f i‖ := by
  obtain ⟨steps,γ,_,hγ,gap,rise⟩ := order_from_traces (a := l) (b := r) G v hτ hc traces
  exact physical_indexed_shell id U P L hφ hφk hφ₀ hp hu hℓ profile hw wt G hk v hv
    hγ gap hb hd hK hH ha hab bounds rise hL hU hoff f V R e y z hn hi hy hr test

#print axioms shell_recurrence
#print axioms uniform_indexed_shell
#print axioms uniform_shell
#print axioms acts_unique
#print axioms reach_all_indexed
#print axioms reach_all_branches
#print axioms local_of_profiles
#print axioms physical_indexed_shell
#print axioms physical_shell

end Helmholtz.Nontrapping.EscapeGraph
end
