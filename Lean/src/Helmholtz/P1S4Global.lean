import Helmholtz.P1S4Selection
import Helmholtz.P1S4Local

/-! Lemma 4.2, C. The uniform family estimate from local constructions
at individual limit metrics. In particular, flow convergence and joint
continuity of a limit flow are no longer separate hypotheses. -/
noncomputable section
open Set Filter Helmholtz.Interfaces Helmholtz.P1Polygon
open Helmholtz.P1S4Selection Helmholtz.P1S4Propagate Helmholtz.P1S4Kernel
open Helmholtz.P1S4Sandwich
open scoped Topology
namespace Helmholtz.P1S4Global

def Charts (m : ℝ → Data.Plane → ℝ) (Ψ : ℝ → ℝ → Pair → Pair)
    (b c : Kernel) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op) (T ε : ℝ) : Prop :=
  ∀ (σ : ℕ → ℝ) (a : Data.Plane → ℝ), Limit m σ a →
    ∃ (K : Set Pair) (ω : ℝ → ℝ) (B C r : ℝ), IsCompact K ∧ Monotone ω ∧
      ContinuousAt ω 0 ∧ ω 0 = 0 ∧ 0 ≤ B ∧ 0 ≤ C ∧ 0 < r ∧
      (∀ x ∈ K, ‖Hamilton a x‖ ≤ B) ∧
      (∀ x ∈ K, ∀ y ∈ K, ‖Hamilton a x-Hamilton a y‖ ≤ ω ‖x-y‖) ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ j : ℕ, ∀ N : ℕ, ∃ H D : ℝ, 0 ≤ H ∧ 0 < D ∧
        ∀ᶠ l in atTop, ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε (σ l) t →
          ∃ (F V : ℕ → Op) (P : Fin j → Op) (W : Op), A (σ l) t = W * F (mesh t d) ∧
            Nonempty (Frame (start m c χ r ε (σ l)) (goal b ε (σ l))
              (retained (Hamilton a) ω C t d) K t d (σ l) H D N F V P W)

theorem rapid (m : ℝ → Data.Plane → ℝ) (hs : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (b c : Kernel) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op) {T ε : ℝ}
    (hT : 0 ≤ T) (he : 0 < ε) (hcharts : Charts m Ψ b c χ A T ε) :
    Rapid A (separatedAt m Ψ b c χ ε) T := by
  intro N
  let R := fun h L => ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε h t → ‖A h t‖ ≤ L*h^N
  apply upgrade R
  · intro h hh L L' hl hL t ht hsep
    exact (hL t ht hsep).trans (mul_le_mul_of_nonneg_right hl (by positivity))
  intro τ hτ
  obtain ⟨ψ,a,Φ,hψ,hlim,hflow⟩ := selection m hs hu Ψ hΨ τ hτ
  let σ := τ ∘ ψ
  obtain ⟨K,ω,B,C,r,hk,hw,ho,hz,hB,hC,hr,hb,hm,hcharts'⟩ := hcharts σ a hlim
  obtain ⟨hσ,ha,hp,hc⟩ := hlim
  obtain ⟨hΦ,hf,_,_,_,hnear⟩ := hflow
  have hex := P1Transfer.uniform_exclusion m hu σ a hσ ha hp hc Φ hΦ hf
    (P1S4Jet.continuous ha hp) hw ho hz hk hT hB hC hr he hb hm
  obtain ⟨d,hexcl,hd',hd⟩ := (hex.and (hcharts'.and self_mem_nhdsWithin)).exists
  obtain ⟨j,hj⟩ := hd'
  obtain ⟨H,D,hH,hD,hdata⟩ := hj N
  let L := total H D d T N (Fintype.card (Fin j))
  have hL : 0 ≤ L := mul_nonneg (P1S4Chain.cost_nonneg hH _ _) (P1S4TubeOps.loss_pos hD _ _).le
  have H' : ∀ᶠ l in atTop, 0 < σ l ∧ σ l < 1 := by
    refine hσ.eventually (p:=fun h => 0 < h ∧ h < 1) ?_
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (Iio_mem_nhds (show (0:ℝ)<1 from zero_lt_one))] with h hh h1
    exact ⟨hh,h1⟩
  obtain ⟨B',hB'⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨ψ,1+L,hψ,by positivity,?_⟩
  filter_upwards [hdata,H',hnear B' T r ε hT hr he] with l hlocal hh hdist
  intro t ht hsep
  obtain ⟨F,V,P,W,hA,⟨f⟩⟩ := hlocal t ht hsep
  change ‖A (σ l) t‖ ≤ (1+L)*(σ l)^N
  rw [hA]
  have hfinal : ‖W * F (mesh t d)‖ ≤ L*(σ l)^(N:ℝ) := by
    apply frame_bound hd ht hh.1 hh.2.le hH hD F V P W f
    intro u hK hstep hin hout
    exact hexcl t ht u hK hstep hin.1 Ψ b c χ _ hsep hin.2.1 hout hin.2.2
      (hdist _ (hB' _ (hK 0 (Nat.zero_le _))) hin.1 t ht)
  rw [Real.rpow_natCast] at hfinal
  exact hfinal.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left one_pos.le)
    (pow_nonneg hh.1.le _))

theorem bounds (m : ℝ → Data.Plane → ℝ) (hsmooth : Smoothing m) (hu : LimitUniqueness m)
    (Ψ : ℝ → ℝ → Pair → Pair)
    (hΨ : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z, Trajectory (m h) z (fun t => Ψ h t z))
    (b c : Kernel) (χ : ℝ → ℝ) (A : ℝ → ℝ → Op) {T ε : ℝ}
    (hT : 0 ≤ T) (he : 0 < ε) (hcharts : Charts m Ψ b c χ A T ε)
    (U W : ℝ → ℝ → Pair → ℂ) (S : Set Pair)
    (hun : ∃ D : ℝ, 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ (r : Data.Plane → Row)
      (u : Data.Plane → State), (∀ x, ‖r x‖ ≤ D/h) ∧ (∀ y, ‖u y‖ ≤ D/h) ∧
      ∀ t, |t| ≤ T → ∃ V : Op, ‖V‖ ≤ 1 ∧ ∀ x : Pair, U h t x = r x.1 (V (u x.2)))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε h t →
      ∀ j, Nonempty (Regular (W h t) (A h t) j))
    (hb : ∀ j : ℕ, ∃ (D : ℝ) (p : ℕ), 0 < D ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ t, |t| ≤ T → separatedAt m Ψ b c χ ε h t → ∃ R : Regular (W h t) (A h t) j, Bounds R S D h p) :
    PropagationBounds U W (separatedAt m Ψ b c χ ε) S T := by
  exact transfer U W A _ S T (rapid m hsmooth hu Ψ hΨ b c χ A hT he hcharts) hun hs hb

#print axioms rapid
#print axioms bounds
end Helmholtz.P1S4Global
end
