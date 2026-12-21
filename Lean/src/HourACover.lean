import HourASymbol

/-!
Compactness is used only for the numerator of the coarea integral.
The exact Hausdorff lower bound is uniform for both coefficients,
including the common-medium limit. The compact set can include all
momenta in the support of the shell, without removing its boundary.
-/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Arc
open Set EqualEnergy
open Helmholtz.ShortSymbol
open scoped Real

variable {N : ℕ} {m n : Plane → ℝ} {B D : Fin N → Symbol} {χ : ℝ → ℝ}
  {x z ξ : Plane} {l u d r R c : ℝ} {K : Set (Plane × Plane)}

def Meets (B D : Fin N → Symbol) (K : Set (Plane × Plane)) :=
  ∀ p ∈ K, ∃ j, 0 < B j p.1 (midpoint p.2) ∧ 0 < D j p.1 (midpoint p.2)

def Lights (χ : ℝ → ℝ) (K : Set (Plane × Plane)) (l u : ℝ) :=
  ∀ p ∈ K, ∀ a ∈ Icc l u, 0 < χ (‖midpoint p.2‖^2/a)

theorem midpoint_positive (hB : ∀ j x y, 0 ≤ B j x y) (hD : ∀ j x y, 0 ≤ D j x y)
    (h₁ : Meets B D K) (h₂ : Lights χ K l u)
    {p : Plane × Plane} (hp : p ∈ K) {a b : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    0 < numerator B D χ p.1 a b (midpoint p.2) (midpoint p.2) := by
  obtain ⟨j,hj,hj'⟩ := h₁ p hp
  have hχ := h₂ p hp a ha
  have hχ' := h₂ p hp b hb
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j,Finset.mem_univ _,?_⟩
  · exact mul_nonneg (mul_nonneg (mul_nonneg (hB _ _ _) (hD _ _ _)) hχ.le) hχ'.le
  · exact mul_pos (mul_pos (mul_pos hj hj') hχ) hχ'

abbrev Coordinate := (Plane × Plane) × (ℝ × ℝ)

def amplitude (B D : Fin N → Symbol) (χ : ℝ → ℝ) (l : ℝ)
    (p : Coordinate) (y v : Plane) :=
  numerator B D χ p.1.1 (max l p.2.1) (max l p.2.2) y v

theorem amplitude_cont (hl : 0 < l)
    (hB : ∀ j, Continuous (Function.uncurry (B j))) (hD : ∀ j, Continuous (Function.uncurry (D j)))
    (hχ : Continuous χ) :
    Continuous (fun p : Coordinate × (Plane × Plane) => amplitude B D χ l p.1 p.2.1 p.2.2) := by
  unfold amplitude numerator
  apply continuous_finsetSum
  intro j _
  have hc (i : Coordinate → ℝ) (hi : Continuous i) (q : Plane × Plane → Plane)
      (hq : Continuous q) :
      Continuous (fun p : Coordinate × (Plane × Plane) => χ (‖q p.2‖^2/max l (i p.1))) :=
    hχ.comp (((hq.comp continuous_snd).norm.pow 2).div
      (continuous_const.max (hi.comp continuous_fst))
      (fun p => (hl.trans_le (le_max_left l (i p.1))).ne'))
  exact ((((hB j).comp ((continuous_fst.fst.fst).prodMk continuous_snd.fst)).mul
    ((hD j).comp (continuous_fst.fst.fst.prodMk continuous_snd.snd))).mul
    (hc _ continuous_snd.fst _ continuous_fst)).mul (hc _ continuous_snd.snd _ continuous_snd)

theorem ellipticity (hl : 0 < l) (hu : l ≤ u)
    (hr : 0 < r) (hR : 0 < R) (hk : IsCompact K) (hne : K.Nonempty)
    (hz : ∀ p ∈ K, r ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ R)
    (hB : ∀ j x y, 0 ≤ B j x y) (hD : ∀ j x y, 0 ≤ D j x y)
    (hχ : ∀ t, 0 ≤ χ t)
    (hc : ∀ j, Continuous (Function.uncurry (B j)))
    (hc' : ∀ j, Continuous (Function.uncurry (D j))) (hχ' : Continuous χ)
    (h₁ : Meets B D K) (h₂ : Lights χ K l u) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ m n : Plane → ℝ,
      (∀ j, RegularLevel m n (B j) (D j) χ) →
      ∀ x z : Plane, (x,z) ∈ K → m x ∈ Icc l u → n x ∈ Icc l u → |m x-n x| ≤ δ →
      c ≤ massSymbol m n B D χ x z * inputWeight m n x := by
  let J := K ×ˢ (Icc l u ×ˢ Icc l u)
  have hj : IsCompact J := hk.prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨p,hp⟩ := hne
  have hn : J.Nonempty := ⟨(p,l,l),hp,⟨le_rfl,hu⟩,⟨le_rfl,hu⟩⟩
  have hp' (q : Coordinate) (hq : q ∈ J) :
      0 < amplitude B D χ l q (midpoint q.1.2) (midpoint q.1.2) := by
    rw [amplitude,max_eq_right hq.2.1.1,max_eq_right hq.2.2.1]
    exact midpoint_positive hB hD h₁ h₂ hq.1 hq.2.1 hq.2.2
  obtain ⟨c,ρ,hw,hρ,tube⟩ := midpoint_tube hj hn (fun q => q.1.2) continuous_fst.snd
    _ (amplitude_cont hl hc hc' hχ') hp'
  let d := min 1 (ρ/(2*R))
  have hd : 0 < d := by unfold d; positivity
  have hs : 2*d*R ≤ ρ := by
    rw [show 2*d*R = d*(2*R) by ring]
    exact (le_div_iff₀ (by positivity : 0 < 2*R)).mp (min_le_right _ _)
  refine ⟨min (l/2) (l*d),((2*π)^2)⁻¹*(r*d*(c/(2*R))),by positivity,by positivity,?_⟩
  intro m n hreg x z hx hm hn hclose
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp hclose
  obtain ⟨h₅,h₆⟩ := hz (x,z) hx
  refine weighted_lower hl hm.1 hn.1 h₃ h₄ hr h₅ h₆ hd (min_le_left _ _) hB hD hχ hreg hw ?_
  intro y v hy hv
  have h := tube ((x,z),m x,n x) ⟨hx,hm,hn⟩ y v (hy.trans hs) (hv.trans hs)
  simpa only [amplitude,max_eq_right hm.1,max_eq_right hn.1] using h

end Helmholtz.Nontrapping.ShellGain.Arc
end
