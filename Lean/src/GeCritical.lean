import GeInitial

/-!
Appendix B.2, lines 2951–2987. Classification C.
Algebraic and differential part of the critical-value argument. The
input identities are deliberately displayed. They still have to be
instantiated on the actual ray and differentiated eikonal equation.
-/

noncomputable section
namespace Helmholtz.Concentration.BTwo.Ge
open Polynomial Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def RealRegular (J : ℕ) (d : ℝ → ℝ) : Prop :=
  ∀ᶠ u in 𝓝 (0:ℝ), ∀ i < J, DifferentiableAt ℝ (iteratedDeriv i d) u

theorem normalized_real {J : ℕ} {d : ℝ → ℝ}
    (hd : RealRegular J d) {i : ℕ} (hi : i ≤ J) :
    nc (fun u => (d u:ℂ)) 0 i = (distanceCoeff d i : ℂ) := by
  let A := fun (j : ℕ) (u : ℝ) => ((iteratedDeriv j d u : ℝ) : ℂ) / (j.factorial:ℂ)
  have h₀ : A 0 =ᶠ[𝓝 (0:ℝ)] (fun u => (d u:ℂ)) := by simp [A]
  have h₁ : ∀ᶠ u in 𝓝 (0:ℝ), ∀ j < J,
      HasDerivAt (A j) (((j+1:ℕ):ℂ)*A (j+1) u) u := by
    filter_upwards [hd] with u hu
    intro j hj
    have he : ((j+1:ℕ):ℂ)*A (j+1) u =
        ((deriv (iteratedDeriv j d) u : ℝ) : ℂ)/(j.factorial:ℂ) := by
      unfold A
      rw [iteratedDeriv_succ,Nat.factorial_succ,Nat.cast_mul]
      field_simp [fact_ne j,step_ne j]
    rw [he]
    exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hu j hj).hasDerivAt).div_const _
  rw [realize A h₀ h₁ i hi]
  simp only [distanceCoeff,A,Complex.ofReal_div,Complex.ofReal_natCast]

theorem end_difference {J d : ℕ} {θ : ℝ} {Φ : PhaseJet} {z z' : Plane}
    {F : Family} {D : P} (b : ℕ → ℂ) (hd : d ≤ 1)
    (hz : ∀ i ≤ J, SmoothAt (J+1) (Φ i z) θ)
    (hz' : ∀ i ≤ J, SmoothAt (J+1) (Φ i z') θ)
    (he₀ : equalRows J θ (F 0) (frozenRows Φ z d))
    (he₁ : equalRows J θ (F 1) (frozenRows Φ z' d))
    (hf : Match J (series J (correction J b) θ (F 1) - series J (correction J b) θ (F 0)) D) :
    ∀ i ≤ J, substituted Φ J z z' θ b d i = D.coeff i := by
  intro i hi
  rw [actual_endpoint b hd hz hz' hi]
  rw [series_congr _ he₀,series_congr _ he₁] at hf
  exact hf i hi

theorem critical_transport {J : ℕ} {θ : ℝ} {Φ : PhaseJet} {z z' : Plane}
    {d : ℝ → ℝ} {g : ℝ → ℝ → ℂ} {v : ℝ → Momentum}
    {m : ℝ → ScalarRows} {b : ℝ → Fin 2 → ScalarRows}
    {F A : Family} {G Z : ℝ → VRows} {H : ℝ → HRows} {W : BaseGradient}
    (hd : RealRegular J d)
    (hz : ∀ i ≤ J, SmoothAt (J+1) (Φ i z) θ)
    (hz' : ∀ i ≤ J, SmoothAt (J+1) (Φ i z') θ)
    (hf₀ : equalRows J θ (F 0) (frozenRows Φ z 0))
    (hf₁ : equalRows J θ (F 1) (frozenRows Φ z' 0))
    (ha₀ : equalRows J θ (A 0) (frozenRows Φ z 1))
    (ha₁ : equalRows J θ (A 1) (frozenRows Φ z' 1))
    (hw : fixedGradient J θ (G 0) W) (hw₀ : W 0 0 = ca) (hw₁ : W 1 0 = sa)
    (hv₀ : v 0 0 0 = ca θ) (hv₁ : v 0 1 0 = sa θ)
    (hg : ∀ t ∈ interiorTime, SmoothAt J (g t) 0)
    (hv : ∀ t ∈ seg, ∀ l, SmoothAt J (v t l) 0)
    (hm : ∀ i ≤ J, SmoothAt J (m 0 i) 0)
    (hb : ∀ t ∈ interiorTime, ∀ l, ∀ i ≤ J, SmoothAt J (b t l i) 0)
    (hG : ∀ t ∈ seg, regularV J θ (G t))
    (hZ : ∀ t ∈ interiorTime, regularV J θ (Z t))
    (hH : ∀ t ∈ interiorTime, ∀ l, regularV J θ (H t l))
    (hH₀ : ∀ t ∈ interiorTime, ∀ l i, H t l i 0 0 θ = 0)
    (hkin : ∀ t ∈ seg, kinetic (v t) =ᶠ[𝓝 (0:ℝ)] polynomialReal J (m t))
    (hspd : ∀ t ∈ interiorTime, (fun u => g t u * polynomialReal J (m t) u)
      =ᶠ[𝓝 (0:ℝ)] (fun u => (d u:ℂ)))
    (heik : equalRows J θ (plain (m 0)) (productRows (G 0) (G 0)))
    (hspace : ∀ t ∈ interiorTime, ∀ l,
      equalRows J θ (plain (b t l)) (productRows (H t l) (G t)))
    (hang : ∀ t ∈ interiorTime,
      equalRows J θ (fun _ _ _ => 0) (productRows (Z t) (G t)))
    (hforce : ∀ l, SingleTrace J (fun t => v t l)
      (fun t u => g t u * polynomialReal J (b t l) u))
    (hphase : ∀ i ≤ J, TableTrace J θ (fun t => F t i)
      (fun t => along (g t) (v t) (G t) i))
    (hangle : ∀ i ≤ J, TableTrace J θ (fun t => A t i)
      (fun t => along (g t) (v t) (Z t) i))
    (hgradient : ∀ l, ∀ i ≤ J, TableTrace J θ (fun t => G t l i)
      (fun t => along (g t) (v t) (H t l) i)) :
    ∃ a : ℕ → ℂ, (∀ j ≤ J, substituted Φ J z z' θ a 1 j = 0) ∧
      ∀ j ≤ J, substituted Φ J z z' θ a 0 j = (distanceCoeff d j : ℂ) := by
  have ht₀ : (0:ℝ) ∈ seg := ⟨le_rfl,zero_le_one⟩
  obtain ⟨a,hinit⟩ := initial_alignment hw hw₀ hw₁ hv₀ hv₁ (hv 0 ht₀) hm
    (hG 0 ht₀) (hkin 0 ht₀) heik
  let p := correction J a
  have hp : Vanish 1 p := correction_zero J a
  have hv' (t : ℝ) (ht : t ∈ interiorTime) := hv t (inside ht)
  have hG' (t : ℝ) (ht : t ∈ interiorTime) := hG t (inside ht)
  have hbb (t : ℝ) (ht : t ∈ interiorTime) (l : Fin 2) :
      Match J (realSeries J (b t l))
        (dot (hseries J p θ (H t) l) (vseries J p θ (G t))) := by
    have h := product_match hp (hH t ht l) (hG' t ht) (hspace t ht l)
    rw [plain_eval] at h
    exact h
  have ht : ∀ t ∈ seg, ∀ l, Match J (vseries J p θ (G t) l) (vStamp J (v t) l) := by
    refine propagate_force (g := fun t => stamp J (g t))
      (H := fun t => hseries J p θ (H t)) (b := fun t l => realSeries J (b t l))
      hinit (fun t hu => hessian_vanish hp (hH₀ t hu)) ?_ ?_ hbb
    · intro l
      exact real_force (hforce l) hg (fun t hu => hb t hu l)
    · intro l
      exact trace_along (Y := fun t => G t l) (F := fun t => H t l)
        hp hg hv' (fun t hu => hH t hu l) (hgradient l)
  have hF := trace_along (Y := F) (F := G) hp hg hv' hG' hphase
  have hA := trace_along (Y := A) (F := Z) hp hg hv' hZ hangle
  have hval := phase_value ht hF (d := stamp J (fun u => (d u:ℂ)))
    (fun t hu => real_speed (hv' t hu) (hg t hu) (hkin t (inside hu)) (hspd t hu))
  have hstat := phase_angle ht hA
    (fun t hu => product_zero hp (hZ t hu) (hG' t hu) (hang t hu))
  refine ⟨a,?_,?_⟩
  · intro i hi
    rw [end_difference a le_rfl hz hz' ha₀ ha₁ hstat i hi]
    simp
  · intro i hi
    rw [end_difference a zero_le_one hz hz' hf₀ hf₁ hval i hi,
      stamp_coeff _ hi,normalized_real hd hi]

#print axioms normalized_real
#print axioms end_difference
#print axioms critical_transport
end Helmholtz.Concentration.BTwo.Ge
end
