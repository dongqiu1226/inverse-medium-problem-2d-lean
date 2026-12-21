import Helmholtz.UniformKernelIteration
import Helmholtz.Block
import Helmholtz.SpectralConstruction

/-!
Proposition 4.1, lines 1273–1352, class C.
The recursion below acts on actual complex L² of the Euclidean plane.
The pair index and test remain fixed during elimination. The choice of
a test depending on the initial scale is made only after elimination.
-/

noncomputable section
namespace Helmholtz.Nontrapping.LongChain
open MeasureTheory Metric Helmholtz2D.FiniteIteration

abbrev Op := Signal →L[ℂ] Signal
abbrev FT := Lp.fourierTransformₗᵢ Plane ℂ

/-- The paper uses angular frequencies. Mathlib's Fourier variable is in cycles. -/
def SymbolOf (L : ℝ → Op) (m : Plane → ℂ) : Prop :=
  ∀ h : ℝ, 0 < h → ∀ v : Signal, ∀ᵐ ξ ∂(volume : Measure Plane),
    FT (L h v) ξ = m ((2 * Real.pi * h) • ξ) * FT v ξ

variable {q L : ℕ} {ι : Type*}

/-- Paper, Proposition 4.1, lines 1294–1308, class C.
The same scalar multiplier bound works at every positive scale. -/
theorem symbol_bound {T : ℝ → Op} {m : Plane → ℂ} {C h : ℝ}
    (hT : SymbolOf T m) (hc : 0 ≤ C) (hm : ∀ ξ, ‖m ξ‖ ≤ C) (hh : 0 < h) :
    ‖T h‖ ≤ C := by
  refine (T h).opNorm_le_bound hc ?_
  intro v
  have hle : ‖FT (T h v)‖ ≤ ‖(C : ℂ) • FT v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hT h hh v, Lp.coeFn_smul (C : ℂ) (FT v)] with ξ hx hs
    rw [hx, hs, Pi.smul_apply, norm_mul, norm_smul, Complex.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hm _) (norm_nonneg _)
  rwa [norm_smul, Complex.norm_of_nonneg hc, FT.norm_map, FT.norm_map] at hle

/-- Paper, Proposition 4.1, lines 1294–1299, class C.
A scalar partition at unit scale gives the operator identity at every h. -/
theorem partition_action (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    {P U : ℝ → Op} {D : Fin q → ℝ → Op} {φ ℓ : Plane → ℂ}
    {ψ : Fin q → Plane → ℂ} (hP : SymbolOf P φ) (hU : SymbolOf U ℓ)
    (hD : ∀ j, SymbolOf (D j) (ψ j))
    (split : ∀ ξ, φ ξ = ∑ j, ψ j ξ * ℓ (σ j • ξ))
    {h : ℝ} (hh : 0 < h) (v : Signal) :
    P h v = ∑ j, D j h (U (σ j*h) v) := by
  apply FT.injective
  rw [map_sum]
  apply Lp.ext
  have hd : ∀ᵐ ξ ∂(volume : Measure Plane), ∀ j : Fin q,
      FT (D j h (U (σ j*h) v)) ξ =
        ψ j ((2*Real.pi*h) • ξ) * FT (U (σ j*h) v) ξ :=
    ae_all_iff.mpr (fun j => hD j h hh _)
  have hu : ∀ᵐ ξ ∂(volume : Measure Plane), ∀ j : Fin q,
      FT (U (σ j*h) v) ξ = ℓ ((2*Real.pi*(σ j*h)) • ξ) * FT v ξ :=
    ae_all_iff.mpr (fun j => hU _ (mul_pos (hσ j) hh) v)
  filter_upwards [hP h hh v, hd, hu,
    Lp.coeFn_fun_finsetSum Finset.univ (fun j => FT (D j h (U (σ j*h) v)))] with ξ hp h₁ h₂ hs
  rw [hp, hs, split, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [h₁ j, h₂ j, smul_smul, show σ j * (2*Real.pi*h) = 2*Real.pi*(σ j*h) by ring, mul_assoc]

/-- Paper, Proposition 4.1, lines 1280–1295, class C.
D is the parametrix, T the sum of the long branches, and W the medium weight.
The order-h commutator is used only on the forcing, never as a rapid remainder. -/
theorem localization_loss (D T W P : Op) {h C : ℝ} (hh : 0 ≤ h) (hc : 0 ≤ C)
    (hd : ‖D‖ ≤ C) (ht : ‖T‖ ≤ C) (hw : ‖W‖ ≤ C)
    (localize : ‖T - T.comp P‖ ≤ C*h) (comm : ‖P.comp W - W.comp P‖ ≤ C*h) :
    let R := D.comp (T.comp W)
    ‖R - R.comp P‖ ≤ 2*C^3*h := by
  let R := D.comp (T.comp W)
  have he : R - R.comp P = D.comp ((T - T.comp P).comp W + T.comp (P.comp W - W.comp P)) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [R, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, map_add, map_sub]
    abel
  change ‖R - R.comp P‖ ≤ _
  rw [he]
  have h₁ := ((T - T.comp P).opNorm_comp_le W).trans
    (mul_le_mul localize hw (norm_nonneg _) (by positivity))
  have h₂ := (T.opNorm_comp_le (P.comp W - W.comp P)).trans
    (mul_le_mul ht comm (norm_nonneg _) hc)
  exact (D.opNorm_comp_le _).trans ((mul_le_mul hd
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) (norm_nonneg _) hc).trans_eq (by ring))

/-- Paper, Proposition 4.1, lines 1284–1301, class C.
Use G and E from the short-time calculation before absorbing the commutator. -/
theorem corrected_forcing (R P : Op) (u v G E : Signal)
    {h C V W : ℝ} (hh : 0 < h) (hh' : h ≤ 1) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hv : ‖v‖ ≤ V) (eqn : u = G - R v + E)
    (hg : ‖G‖ ≤ C * Real.sqrt h * (W + V))
    (he : ‖E‖ ≤ C * h ^ (3/4:ℝ) * ‖v‖)
    (hl : ‖R - R.comp P‖ ≤ C*h) :
    ‖u + R (P v)‖ ≤ (2*C) * Real.sqrt h * (W + V) + (2*C) * h ^ (3/4:ℝ) * V := by
  have hv₀ := (norm_nonneg v).trans hv
  have hpow : h ≤ h ^ (3/4:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hh hh'
      (by norm_num : (3/4:ℝ) ≤ 1)
  have hl' : ‖(R - R.comp P) v‖ ≤ C * h ^ (3/4:ℝ) * V :=
    ((R - R.comp P).le_opNorm v).trans
      (mul_le_mul (hl.trans (mul_le_mul_of_nonneg_left hpow hC)) hv (norm_nonneg _) (by positivity))
  have h₀ : u + R (P v) = G + E - (R - R.comp P) v := by
    rw [eqn, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [h₀]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hg (he.trans (mul_le_mul_of_nonneg_left hv (by positivity))))) hl').trans ?_)
  linarith only [show 0 ≤ C * Real.sqrt h * (W + V) by positivity]

/-- A uniform window for the same family of all admissible tests.
Admissibility and V are independent of the scale being iterated. -/
def Auxiliary (U : ℝ → Op) (ok : ι → Signal → Prop) (V : Signal → ℝ)
    (ev : ι → Signal → ℝ → ℝ) (A B H d : ℝ) : Prop :=
  ∀ i, ∀ v : Signal, ok i v → ∀ h : ℝ, 0 < h → h < d →
    IntegrableOn (fun k => ev i v k ^ 2) (Set.Icc (A/h) (B/h)) →
    ‖U h v‖ ≤ H * Real.sqrt h * (window (ev i v) A B h + V v)

/-- Paper, Proposition 4.1, lines 1284–1316, class C.
Uniformly eliminate the long branches on a common reference patch.
The estimates for G,E and the distributional localization are still
separate mathematical prerequisites. The recursion and its budget are derived. -/
theorem uniform_long_auxiliary [Nonempty ι]
    (σ : Fin q → ℝ) (hσ : ∀ j, 0 < σ j)
    (U P : ℝ → Op) (D : Fin q → ℝ → Op) (R : ι → ℝ → Op)
    (ok : ι → Signal → Prop) (V : Signal → ℝ) (ev : ι → Signal → ℝ → ℝ)
    (w : ι → Plane → ℝ) {a b C d r γ : ℝ}
    (ha : 0 < a) (hab : a < b) (hc : 0 ≤ C) (hd : 0 < d) (hr : 0 < r) (hγ : 0 < γ)
    (hw : ∀ i, ContinuousOn (w i) (closedBall (0 : Plane) r))
    (gap : ∀ i, ∀ x ∈ closedBall (0 : Plane) r, ∀ y ∈ closedBall (0 : Plane) r,
      w i x - w i y < (L:ℝ)*γ)
    {φ ℓ : Plane → ℂ} {ψ : Fin q → Plane → ℂ}
    (hP : SymbolOf P φ) (hU : SymbolOf U ℓ) (hD : ∀ j, SymbolOf (D j) (ψ j))
    (split : ∀ ξ, φ ξ = ∑ j, ψ j ξ * ℓ (σ j • ξ))
    (hℓ : ∀ ξ, ‖ℓ ξ‖ ≤ C) (hψ : ∀ j ξ, ‖ψ j ξ‖ ≤ C)
    (hR : ∀ i h, 0 < h → h < d → ‖R i h‖ ≤ C ∧ ‖R i h - (R i h).comp (P h)‖ ≤ C*h)
    (rapid : ∀ p : ℝ, 0 < p → ∃ c d' : ℝ, 0 ≤ c ∧ 0 < d' ∧
      ∀ i, ∀ h : ℝ, 0 < h → h < d' → ∀ j, ∃ T : Op,
        ‖(R i h).comp (D j h) - T‖ ≤ c * h ^ p ∧ ∃ K : PlaneKernel,
          RepresentsKernel K T ∧ Distribution.dsupport K ⊆ orderedRegion r (w i) γ)
    (hv : ∀ i v, ok i v → ‖v‖ ≤ V v)
    (gr : ∀ i v, ok i v → ∀ h : ℝ, 0 < h → h < d → ∃ G E : Signal,
      U h v = G - R i h v + E ∧
      ‖G‖ ≤ C * Real.sqrt h * (window (ev i v) a b h + V v) ∧
      ‖E‖ ≤ C * h ^ (3/4:ℝ) * ‖v‖) :
    ∃ A B H d₀ : ℝ, 0 < A ∧ A < B ∧ 0 < H ∧ 0 < d₀ ∧ Auxiliary U ok V ev A B H d₀ := by
  let T := fun (p : ι × Signal) (h : ℝ) j => (R p.1 h).comp (D j h)
  let u := fun (p : ι × Signal) h => U h p.2
  let g := fun (p : ι × Signal) h => u p h + R p.1 h (P h p.2)
  obtain ⟨M, hM, hit⟩ := uniform_kernel_iteration (L := L) σ hσ T u g
    hr hγ hd (mul_nonneg hc hc) (fun p => w p.1) (fun p => hw p.1) (fun p => gap p.1)
    (by
      intro p h hh _
      have he := partition_action σ hσ hP hU hD split hh p.2
      simp only [g, u, T, he, map_sum, ContinuousLinearMap.comp_apply, add_sub_cancel_right])
    (fun p h hh hd' j => ((R p.1 h).opNorm_comp_le (D j h)).trans
      (mul_le_mul (hR _ _ hh hd').1 (symbol_bound (hD j) hc (hψ j) hh) (norm_nonneg _) hc))
    (by
      intro p hp
      obtain ⟨c, d', hc', hd', h⟩ := rapid p hp
      exact ⟨c, d', hc', hd', fun i => h i.1⟩)
  obtain ⟨N, h₁, hN, hh₁, hit'⟩ := hit (1/2) (by norm_num)
  obtain ⟨A, B, D₀, hA, hAB, hD₀, enc⟩ := enclose_windows σ hσ L ha hab
  obtain ⟨D₁, hD₁, small⟩ := shrink_scales σ hσ L (by positivity : 0 < min d 1)
  let cost := (2*C) * Real.sqrt D₀ * (Real.sqrt D₀ + 2)
  have hc' : 0 ≤ cost := by unfold cost; positivity
  let S := scales σ L
  let H := M * (S.card:ℝ) * cost + N * C
  have hH : 0 ≤ H := by unfold H; positivity
  refine ⟨A, B, H+1, min h₁ (min d 1 / D₁), hA, hAB, by positivity, by positivity, ?_⟩
  intro i v admiss h hh hh' hi
  obtain ⟨h₁', h₂'⟩ := lt_min_iff.mp hh'
  obtain ⟨s₀, hs₀, _, bound⟩ := hit' (i,v) h hh h₁'
  have hv' := hv i v admiss
  have hv₀ := (norm_nonneg _).trans hv'
  have hw₀ := window_nonneg (ev i v) A B h
  let Z := Real.sqrt h * (window (ev i v) A B h + V v)
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hsum : (∑ s ∈ S, ‖g (i,v) (s*h)‖) ≤ (S.card:ℝ) * (cost * Z) := by
    calc
      _ ≤ ∑ _s ∈ S, cost * Z := by
        refine Finset.sum_le_sum ?_
        intro s hs
        obtain ⟨hsh, hsh', _⟩ := small h hh h₂' s hs
        obtain ⟨hdom, hone⟩ := lt_min_iff.mp hsh'
        obtain ⟨G, E, heq, hg, he⟩ := gr i v admiss _ hsh hdom
        obtain ⟨hsD, hlo, hhi⟩ := enc s hs
        exact forcing_bound (by positivity : 0 ≤ 2*C) hv₀ hh (scales_pos σ hσ L s hs)
          hsD hone.le hlo hhi hi (corrected_forcing (R i (s*h)) (P (s*h)) _ v G E hsh
            hone.le hc (window_nonneg _ _ _ _) hv' heq hg he (hR i _ hsh hdom).2)
      _ = _ := by simp
  have hur : ‖u (i,v) (s₀*h)‖ ≤ C * (window (ev i v) A B h + V v) := by
    have hU' := symbol_bound hU hc hℓ (mul_pos (scales_pos σ hσ L s₀ hs₀) hh)
    exact ((U (s₀*h)).le_opNorm v).trans
      (mul_le_mul hU' (hv'.trans (le_add_of_nonneg_left hw₀)) (norm_nonneg _) hc)
  rw [← Real.sqrt_eq_rpow] at bound
  calc
    _ ≤ H * Z := by
      refine bound.trans ((add_le_add (mul_le_mul_of_nonneg_left hsum hM.le)
        (mul_le_mul_of_nonneg_left hur (by positivity : 0 ≤ N * Real.sqrt h))).trans_eq ?_)
      unfold H Z
      ring
    _ ≤ (H+1) * Z := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hZ
    _ = _ := by unfold Z; ring

/-- Paper, Proposition 4.1, line 1317, class C.
Each reference patch can have its own elimination length, dilations and decay
threshold. Only the external operator, test norm and measured error are shared. -/
theorem merge_patches {κ : Type*} [Fintype κ] [Nonempty κ]
    (U : ℝ → Op) (ok : κ → ι → Signal → Prop) (V : Signal → ℝ)
    (ev : ι → Signal → ℝ → ℝ) (hv : ∀ j i v, ok j i v → 0 ≤ V v)
    (patch : ∀ j, ∃ A B H d : ℝ, 0 < A ∧ A < B ∧ 0 < H ∧ 0 < d ∧
      Auxiliary U (ok j) V ev A B H d) :
    ∃ A B H d : ℝ, 0 < A ∧ A < B ∧ 0 < H ∧ 0 < d ∧
      Auxiliary U (fun i v => ∃ j, ok j i v) V ev A B H d := by
  classical
  choose a b c d h using patch
  obtain ⟨i₁, _, h₁⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  obtain ⟨i₂, _, h₂⟩ := Finset.exists_max_image Finset.univ b Finset.univ_nonempty
  obtain ⟨i₃, _, h₃⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  obtain ⟨i₄, _, h₄⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨a i₁, b i₂, c i₃, d i₄, (h i₁).1, (h i₁).2.1.trans_le
    (h₂ i₁ (Finset.mem_univ _)), (h i₃).2.2.1, (h i₄).2.2.2.1, ?_⟩
  intro i v hadm t ht ht' hi
  obtain ⟨j, hj⟩ := hadm
  have hlo := h₁ j (Finset.mem_univ _)
  have hhi := h₂ j (Finset.mem_univ _)
  have hh := ht'.trans_le (h₄ j (Finset.mem_univ _))
  have hint := hi.mono_set (Set.Icc_subset_Icc (div_le_div_of_nonneg_right hlo ht.le)
    (div_le_div_of_nonneg_right hhi ht.le))
  have hw : window (ev i v) (a j) (b j) t ≤ window (ev i v) (a i₁) (b i₂) t := by
    simpa only [one_mul, Real.sqrt_one] using window_scale (a := a j) (b := b j)
      (A := a i₁) (B := b i₂) (s := 1) (D := 1)
      ht zero_lt_one le_rfl (by simpa using hlo) (by simpa using hhi) hi
  have hpos := (h i₃).2.2.1
  exact ((h j).2.2.2.2 i v hj t ht hh hint).trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (h₃ j (Finset.mem_univ _)) (Real.sqrt_nonneg _))
      (add_le_add hw le_rfl) (add_nonneg (window_nonneg _ _ _ _) (hv j i v hj)) (by positivity))

/-- Paper, Proposition 4.1, lines 758–767 and 1286, class C.
The angular representative is forced by the normalized L² Fourier transform
of the actual difference, including the factor 2π in the change of variables. -/
theorem radial_representation (U : ℝ → Op) (ℓ : ℝ → ℂ)
    (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖)) (x y : Data.Medium) {h : ℝ} (hh : 0 < h) :
    AngularRepresentative (U h (contrast x y))
      (fun ξ => ℓ (h * ‖ξ‖) * mediumProfile x y ξ) := by
  have ht : 0 < turn := by unfold turn; positivity
  have hq := Measure.quasiMeasurePreserving_smul (volume : Measure Plane) (inv_ne_zero ht.ne')
  have he : (FT (U h (contrast x y)) : Plane → ℂ) =ᵐ[volume]
      fun ξ => ℓ ‖(turn*h) • ξ‖ * FT (contrast x y) ξ := hu h hh _
  have hr := profile_rep x y
  unfold AngularRepresentative at hr ⊢
  filter_upwards [hq.ae_eq he, hr] with η hη hrep
  change FT (U h (contrast x y)) (turn⁻¹ • η) =
    ℓ ‖(turn*h) • (turn⁻¹ • η)‖ * FT (contrast x y) (turn⁻¹ • η) at hη
  rw [smul_smul, show turn*h*turn⁻¹ = h by field_simp <;> ring, norm_smul, Real.norm_of_nonneg hh.le] at hη
  change ℓ (h * ‖chart η‖) * mediumProfile x y (chart η) =
    turn⁻¹ • FT (U h (contrast x y)) (turn⁻¹ • η)
  rw [chart.norm_map, hrep, hη, Complex.real_smul, Complex.real_smul]
  change ℓ (h*‖η‖) * (↑(turn⁻¹) * FT (contrast x y) (turn⁻¹ • η)) =
    ↑(turn⁻¹) * (ℓ (h*‖η‖) * FT (contrast x y) (turn⁻¹ • η))
  ring

/-- Paper, Proposition 4.1, line 1351, class C.
Obtain the far-pair h² gain from the uniform Fourier form of the H² prior.
The weighted L² representative does not depend on the scale. -/
theorem high_shell {U : ℝ → Op} {ℓ : ℝ → ℂ} {D C h : ℝ} {v g : Signal}
    (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖)) (hd : 0 ≤ D) (hh : 0 < h)
    (hl : ∀ r : ℝ, 0 ≤ r → ‖ℓ r‖ ≤ D * r^2) (hc : ‖g‖ ≤ C)
    (hg : ∀ᵐ ξ ∂(volume : Measure Plane), ‖g ξ‖ = (turn * ‖ξ‖)^2 * ‖FT v ξ‖) :
    ‖U h v‖ ≤ D * C * h^2 := by
  have ht : 0 < turn := by unfold turn; positivity
  have hD : 0 ≤ D*h^2 := by positivity
  have hle : ‖FT (U h v)‖ ≤ ‖((D*h^2 : ℝ) : ℂ) • g‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu h hh v, hg, Lp.coeFn_smul ((D*h^2 : ℝ) : ℂ) g] with ξ hu' hg' hs
    rw [hs, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hD, hg', hu', norm_mul]
    refine (mul_le_mul_of_nonneg_right (hl _ (norm_nonneg _)) (norm_nonneg _)).trans_eq ?_
    change D * ‖(turn*h) • ξ‖ ^ 2 * ‖FT v ξ‖ =
      D * h^2 * ((turn * ‖ξ‖)^2 * ‖FT v ξ‖)
    rw [norm_smul, Real.norm_of_nonneg (mul_pos ht hh).le]
    ring
  rw [FT.norm_map, norm_smul, Complex.norm_of_nonneg hD] at hle
  exact hle.trans ((mul_le_mul_of_nonneg_left hc hD).trans_eq (by ring))

/-- Paper, Proposition 4.1, lines 1319–1351, class C.
An application of the uniform test estimate to a test chosen at the base h.
The low/high comparison, truncation, separated output and off-diagonal
prior must still be obtained from the physical operators. -/
theorem radial_blocks (S : Set Data.Medium) (F : Data.Forward)
    (pair : ι → Data.Medium × Data.Medium)
    (U : ℝ → Op) (ℓ : ℝ → ℂ) (ok : ι → Signal → Prop)
    (V : Signal → ℝ) (ev : ι → Signal → ℝ → ℝ)
    {A B H d C C₁ ε d' D : ℝ} (ha : 0 < A) (hab : A < B) (hH : 0 < H)
    (hd : 0 < d) (hc : 0 < C) (hc₁ : 0 < C₁) (hε : 0 < ε) (hd' : 0 < d')
    (hℓ : ∀ r ∈ Set.Icc (1:ℝ) 2, ℓ r = 1) (hu : SymbolOf U (fun ξ => ℓ ‖ξ‖))
    (hD : 0 ≤ D) (hl : ∀ r : ℝ, 0 ≤ r → ‖ℓ r‖ ≤ D * r^2)
    (prior : ∀ x ∈ S, ∀ y ∈ S, ∃ g : Signal, ‖g‖ ≤ C ∧
      ∀ᵐ ξ ∂(volume : Measure Plane), ‖g ξ‖ = (turn * ‖ξ‖)^2 * ‖FT (contrast x y) ξ‖)
    (aux : Auxiliary U ok V ev A B H d) (hv : ∀ i v, ok i v → 0 ≤ V v)
    (hi : ∀ x ∈ S, ∀ y ∈ S, ∀ κ K : ℝ, 0 < κ →
      IntegrableOn (fun k => Data.mismatch F x y k ^ 2) (Set.Icc κ K))
    (physical : ∀ x ∈ S, ∀ y ∈ S, ∀ h : ℝ, 0 < h → h < d' →
      let f := mediumProfile x y
      let Y := negativeNorm f
      (∃ i v, pair i = (x,y) ∧ ok i v ∧
        IntegrableOn (fun k => ev i v k ^ 2) (Set.Icc (A/h) (B/h)) ∧
        (∀ k ∈ Set.Icc (A/h) (B/h), 0 ≤ ev i v k ∧
          ev i v k ≤ C * (Data.mismatch F x y k + Y)) ∧
        V v ≤ C * quarterClosed f (C₁/h) ∧
        ‖U h (contrast x y - v)‖ ≤ C * h * Y) ∨
      ε ≤ Y) :
    ∃ b : Helmholtz.Main.RadialBlocks S F,
      b.a = A ∧ b.b = B ∧ b.C₁ = C₁ ∧ b.ℓ = ℓ ∧
      b.op = fun x y h => U h (contrast x y) := by
  let K := max (max C H) (D*C)
  have hck : C ≤ K := (le_max_left C H).trans (le_max_left _ _)
  have hhk : H ≤ K := (le_max_right C H).trans (le_max_left _ _)
  have hk : 0 < K := hc.trans_le hck
  have hb : 0 < blockCost K ε A B := by unfold blockCost; positivity
  have bound : ∀ x ∈ S, ∀ y ∈ S, ∀ h : ℝ, 0 < h → h < min d (min d' 1) →
      ‖U h (contrast x y)‖ ≤ blockCost K ε A B * Real.sqrt h *
        window (Data.mismatch F x y) A B h + blockCost K ε A B * Real.sqrt h *
        (quarterClosed (mediumProfile x y) (C₁/h) + negativeNorm (mediumProfile x y)) := by
    intro x hx y hy h hh hs
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
    obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
    let Y := negativeNorm (mediumProfile x y)
    let X := quarterClosed (mediumProfile x y) (C₁/h)
    have hX : 0 ≤ X := Real.sqrt_nonneg _
    have hY : 0 ≤ Y := Real.sqrt_nonneg _
    rw [← mul_add]
    refine frequency_block hh h₄.le hab.le hk.le hε hX hY
      (hi x hx y hy _ _ (div_pos ha hh)) ?_
    rcases physical x hx y hy h hh h₃ with ⟨i,v,_,hoks,hint,hcomp,htr,hsep⟩ | hfar
    · refine Or.inl ⟨ev i v, V v, ‖U h v‖, hint, ?_, htr.trans
        (mul_le_mul_of_nonneg_right hck hX), ?_, ?_⟩
      · intro k hmem
        obtain ⟨hpos,hb'⟩ := hcomp k hmem
        exact ⟨hpos,hb'.trans (mul_le_mul_of_nonneg_right hck
          (add_nonneg (Data.mismatch_nonneg _ _ _ _) hY))⟩
      · exact (aux i v hoks h hh h₁ hint).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhk (Real.sqrt_nonneg _))
            (add_nonneg (window_nonneg _ _ _ _) (hv i v hoks)))
      · have he : U h (contrast x y) = U h v + U h (contrast x y - v) := by
          rw [map_sub]; abel
        rw [he]
        exact (norm_add_le _ _).trans (add_le_add le_rfl (hsep.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hck hh.le) hY)))
    · obtain ⟨g, hnorm, hfour⟩ := prior x hx y hy
      exact Or.inr ⟨hfar, (high_shell hu hD hh hl hnorm hfour).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  let result : Helmholtz.Main.RadialBlocks S F :=
    { ℓ := ℓ
      op := fun x y h => U h (contrast x y)
      a := A
      b := B
      h₀ := min d (min d' 1)
      C := blockCost K ε A B
      C₁ := C₁
      ha := ha
      hab := hab
      hh := by positivity
      hC := hb
      hc := hc₁
      one := hℓ
      multiplier := fun x _ y _ _ h => radial_representation U ℓ hu x y h
      integral := hi
      estimate := bound }
  exact ⟨result, rfl, rfl, rfl, rfl, rfl⟩

#print axioms symbol_bound
#print axioms partition_action
#print axioms localization_loss
#print axioms corrected_forcing
#print axioms uniform_long_auxiliary
#print axioms merge_patches
#print axioms radial_representation
#print axioms high_shell
#print axioms radial_blocks
end Helmholtz.Nontrapping.LongChain
end
