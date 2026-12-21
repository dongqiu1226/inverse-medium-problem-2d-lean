import CnGaussian

/-!
Lemma 2.1 and Appendix A, lines 2726–2738. Construct the classical curvature strip, then derive the shrinking circle needed by the arrival-time construction.
-/
noncomputable section
open Set Filter
open scoped Topology Real ContDiff
open Helmholtz.Concentration Helmholtz.Concentration.Virial
open Helmholtz.Concentration.Shortening.Frenet
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

variable {m : Fn} {P : ℝ → ℝ} {Y : Family} {I : Set ℝ} {C t u ρ : ℝ}

theorem angle_strips (hs : ContDiff ℝ ∞ m) (hm : Coefficient m C)
    (hf : flatOutside m ρ) (hρ : 0 < ρ) (hI : Running I) (h : Classical I Y)
    (g : ShorteningLaw m I Y P) (hY : Y 0 = circle ρ) (hP : P 0 = π*ρ) :
    HasCharts m ρ I P Y := by
  intro L hL hLp
  obtain ⟨b,hb,hLb⟩ := hI.later hL hLp
  have hb' := (hLp.trans hLb).le
  have hσ : SliceSmooth b (curvature m P Y) :=
    fun s hs' v => (speeds_smooth hs hm h g (hI.before _ hb hs') v).2
  let k := prolong b (curvature m P Y)
  let K := pullTime b (ambient m Y)
  have he (s : ℝ) (hₛ : s ∈ Ioc 0 L) (v : ℝ) :
      unpair k =ᶠ[𝓝 (s,v)] unpair (curvature m P Y) :=
    hσ.near ⟨hₛ.1,hₛ.2.trans_lt hLb⟩ v
  have hd (s : ℝ) (hₛ : s ∈ Ioc 0 L) (v : ℝ) :
      DifferentiableAt ℝ (k s) v ∧ DifferentiableAt ℝ (U k s) v ∧
        ContinuousAt (U (U k) s) v := by
    have hi := hI.before _ hL (show s ∈ Icc 0 L from ⟨hₛ.1.le,hₛ.2⟩)
    exact curvature_differences hs hm h g hi (hI.positive _ hi hₛ.1) v (he s hₛ v)
  have h₀ : k 0 = fun _ => 1/ρ := by
    unfold k
    rw [hσ.value (show (0:ℝ) ∈ Icc 0 b from ⟨le_rfl,hb'⟩)]
    funext v
    rw [curvature_circle hm hf hρ g hI.start hY hP,curvature_initial hm hf hρ]
  refine ⟨slip m P Y,k,K,hσ.cont hb',
    pull_cont hb' (fun s hs' v => ambient_at hs hm h (hI.before _ hb hs') v),?_,?_,?_,
    fun s hₛ v => (hd s hₛ v).1,fun s hₛ v => (hd s hₛ v).2.1,?_,?_⟩
  · intro s hₛ
    rcases hₛ.1.eq_or_lt with rfl|hp
    · rw [h₀]
      intro v
      rfl
    have hi := hI.before _ hL hₛ
    unfold k
    rw [hσ.value (show s ∈ Icc 0 b from ⟨hp.le,hₛ.2.trans hLb.le⟩)]
    exact curvature_period hm h P hi (hI.positive _ hi hp)
  · intro v _
    have he' : (fun s => T k s v) = fun s => pullTime b (T (curvature m P Y)) s v :=
      funext (hσ.derivative hb' v)
    rw [he']
    exact hσ.fixed hb' v
  · intro s hₛ
    rcases hₛ.1.eq_or_lt with rfl|hp
    · have h₁ : U k 0 = fun _ => 0 := by
        funext y
        rw [U,h₀]
        exact (hasDerivAt_const y (1/ρ : ℝ)).deriv
      have h₂ : U (U k) 0 = fun _ => 0 := by
        funext y
        rw [U,h₁]
        exact (hasDerivAt_const y (0 : ℝ)).deriv
      rw [h₂]
      exact continuous_const
    exact continuous_iff_continuousAt.mpr (fun v => (hd s ⟨hp,hₛ.2⟩ v).2.2)
  · intro s hₛ v
    have hi := hI.before _ hL (show s ∈ Icc 0 L from ⟨hₛ.1.le,hₛ.2⟩)
    obtain ⟨θ,hθ⟩ := arc_exists hs hm h g hi (hI.positive _ hi hₛ.1)
      (he s hₛ v) (hd s hₛ v).2.1
    refine ⟨θ,hθ,?_⟩
    rw [chart_gaussian g hi]
    unfold K pullTime
    rw [pin_identity (show s ∈ Icc 0 b from ⟨hₛ.1.le,hₛ.2.trans hLb.le⟩)]
  · intro v _
    rw [h₀,curvature_initial hm hf hρ]

theorem circle_existence (hT : SurfaceTheorem) (hD : SignedCollar) (hρ : 0 < ρ) :
    CircleExistence C ρ := by
  intro n hs hn hf hl
  obtain ⟨I,Y,P,φ,hI,hY,hP,h,g,hM,hd⟩ := surface_start hT hD hn hs hf hρ
  have hc := angle_strips hs hn hf hρ hI h g hY hP
  obtain ⟨D,p,E,he⟩ := circle_solution hn hf hl hρ hI h g hY hP hd hc hM
  exact ⟨D,p,E,P,_,_,he⟩

#print axioms angle_strips
#print axioms circle_existence

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
