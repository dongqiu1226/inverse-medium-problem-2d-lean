import ReflectedComparison

/- Quantitative signed comparison for a C² perturbation. The first
order chord integral is retained in this estimate of the difference
of squared distances. Cancellation is used only in the corollary. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace Helmholtz.Concentration.Virial
open Lines Lines.Endpoint BTwo

def cap (g : Plane → ℝ) (ε δ : ℝ) : Prop :=
  ContDiff ℝ 2 g ∧ tsupport g ⊆ K ∧
    (∀ z, |g z| ≤ ε) ∧ (∀ z, ‖fderiv ℝ g z‖ ≤ ε) ∧
      ∀ z, ‖iteratedFDeriv ℝ 2 g z‖ ≤ δ

variable {g : Plane → ℝ} {ε δ : ℝ} {x y : Plane}

theorem cap.bounds (hc : cap g ε δ) (hle : ε ≤ δ) :
    (∀ i : ℕ, i ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ i g z‖ ≤ δ) ∧
    (∀ z w, |g z-g w| ≤ δ*‖z-w‖) ∧
    (∀ z w, ‖fderiv ℝ g z-fderiv ℝ g w‖ ≤ δ*‖z-w‖) := by
  obtain ⟨hg,_,h₀,h₁,h₂⟩ := hc
  refine ⟨?_,?_,gradient_lipschitz hg h₂⟩
  · intro i hi z
    interval_cases i
    · simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using (h₀ z).trans hle
    · simpa only [norm_iteratedFDeriv_one] using (h₁ z).trans hle
    exact h₂ z
  intro z w
  rw [← Real.norm_eq_abs]
  exact (convex_univ : Convex ℝ (univ : Set Plane)).norm_image_sub_le_of_norm_fderiv_le
    (fun v _ => hg.differentiable (by norm_num) v)
    (fun v _ => (h₁ v).trans hle) (mem_univ w) (mem_univ z)

theorem cap.ray (hc : cap g ε δ) (hle : ε ≤ δ) (hd : δ ≤ 1/2000)
    (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    let n := fun z => 1+g z
    Coefficient n 2 ∧ (∀ z, 1/2 ≤ n z) ∧ (∀ z, |n z-1| ≤ ε) ∧
      (∀ z, ‖fderiv ℝ n z‖ ≤ ε) ∧
      (∀ z w, |n z-n w| ≤ ‖z-w‖/2000) ∧
      (∀ z w, ‖fderiv ℝ n z-fderiv ℝ n w‖ ≤ ‖z-w‖/2000) ∧
      ∃ X P : ℝ → Plane, ∃ T : ℝ, joins n x y X P T ∧ optical n x y = 2*T := by
  have hj (i : ℕ) (hi : i ≤ 2) (z : Plane) :
      ‖iteratedFDeriv ℝ i g z‖ ≤ 1/2000 := ((hc.bounds hle).1 i hi z).trans hd
  obtain ⟨hg,hs,h₀,h₁,_⟩ := hc
  obtain ⟨hm,hv,_,_,_,ho⟩ := small_optics hg hs hj
  obtain ⟨_,_,_,_,_,hf,hD⟩ := small_control hg hj
  obtain ⟨X,P,T,ht,hx',hy',h,he,hb,hl,hL,_⟩ := ho x hx y hy hne
  refine ⟨hm,fun z => (hv z).1,?_,?_,hf,hD,X,P,T,⟨ht,hx',hy',h,he,hb,hl⟩,hL⟩
  · intro z
    simpa using h₀ z
  intro z
  have hh : fderiv ℝ (fun u => 1+g u) z = fderiv ℝ g z :=
    (((hg.differentiable (by norm_num)) z).hasFDerivAt.const_add 1).fderiv
  rw [hh]
  exact h₁ z

theorem reflected_square (hc : cap g ε δ) (hn : cap (fun z => -g z) ε δ)
    (hle : ε ≤ δ) (hd : δ ≤ 1/2000)
    (hx : x ∈ K) (hy : y ∈ K) (hne : x ≠ y) :
    let p := optical (fun z => 1+g z) x y
    let q := optical (fun z => 1+ -g z) x y
    0 < p ∧ 0 < q ∧
    q^2 - p^2 + 2*‖y-x‖^2*(∫ t in (0:ℝ)..1, g (chord x y t)) ≤
      3872*p*δ*ε^2 := by
  obtain ⟨hm,hl,h₀,h₁,_,_,X,P,T,hj,hT⟩ := hc.ray hle hd hx hy hne
  obtain ⟨hm',hl',_,_,hf',hD',Z,Q,S,hk,hS⟩ := hn.ray hle hd hx hy hne
  obtain ⟨_,hf,hD⟩ := hc.bounds hle
  have ht := hj.1
  have hs := hk.1
  have hg := hc.1.differentiable (by norm_num)
  have h0 := hc.2.2.1
  have hδ := ((abs_nonneg _).trans (h0 x)).trans hle
  have hx' : ‖x‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hx
  have hy' : ‖y‖ ≤ 1/3 := by simpa [K,mem_closedBall] using hy
  have hd' : ‖y-x‖ ≤ 1 := by linarith [norm_sub_le y x]
  let Y := fun t => X (T*t)-chord x y t
  let V := fun t => raySpeed (fun z => 1+g z) X P T (T*t)-(y-x)
  let γ := fun t => chord x y t - Y t
  obtain ⟨hy₀,hy₁,hγ₀,hγ₁,hv⟩ :=
    reflection_data hj.2.2.2.1 hj.2.1 hj.2.2.1
  have hfcont : Continuous (fun t => g (chord x y t)) :=
    hg.continuous.comp (show Continuous (chord x y) by unfold chord; fun_prop)
  have hint := comparison_integrated (Y := Y) (V := V) (γ := γ)
    (D := y-x) (L := 4*T^2+7744*T*δ*ε^2)
    hm' hl' hf' hD' hk hγ₀ hγ₁ hy₀ hy₁ hfcont
  have hu : 4*S^2+2*‖y-x‖^2*(∫ t in (0:ℝ)..1, g (chord x y t)) ≤
      4*T^2+7744*T*δ*ε^2 := by
    apply hint
    intro t h
    refine ⟨(hv t).1,(hv t).2,?_⟩
    obtain ⟨hY,hV⟩ := chord_drift hm hl h₀ h₁ hj t h
    have hw := reflected_bound (z := chord x y t) (Y := Y t) (D := y-x) (W := V t)
      hδ hg (fun z => (h0 z).trans hle) hf hD hd' ht hY hV
    have he := (at_speed hm hl hj.2.2.2.1 hj.2.2.2.2.1 ht (T*t)).1
    have hp : chord x y t + Y t = X (T*t) := by unfold Y; abel
    have hq : y-x + V t = raySpeed (fun z => 1+g z) X P T (T*t) := by unfold V; abel
    rw [hp,hq,he] at hw
    change (1+ -g (chord x y t - Y t))*‖y-x-V t‖^2 +
      4*inner ℝ (y-x) (V t) + 2*g (chord x y t)*‖y-x‖^2 ≤ _
    rw [← sub_eq_add_neg]
    linarith
  dsimp only
  rw [hT,hS]
  exact ⟨by linarith [ht.1],by linarith [hs.1],by linarith⟩

#print axioms cap.bounds
#print axioms cap.ray
#print axioms reflected_square
end Helmholtz.Concentration.Virial
end
