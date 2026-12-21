import Helmholtz.P1S5Endpoints

/-!
Class C. Lemma 5.9, source/main.tex 3197–3206.
Pass from bounds for single endpoint corrections before projection and
a transport gain in the exterior region to estimates for chord phases.
-/
noncomputable section
namespace Helmholtz.P1S5Angular
open Helmholtz.Concentration Helmholtz.P1ChordArea Helmholtz.P1Flow Set Real

set_option maxHeartbeats 1250000

variable {Φ Ψ : ℝ → PhaseJet} {J i k : ℕ} {ρ c p h B α : ℝ}

def ProjectionData (Φ : ℝ → PhaseJet) (J i : ℕ) (ρ p B : ℝ) :=
  ∀ h ∈ Ioo 0 ρ, ∀ x : Plane, ‖x‖ = 1/3 →
    Correction J h p B (Φ h i x) ∧
    (1/4 ≤ |x 1| → Correction J h p (B*h^((J:ℝ)+2)) (Φ h i x))

theorem diff_bound {f g : ℝ → ℂ} (hf : Correction J h p B f)
    (hg : Correction J h p B g) (hh : 0 < h) (hk : k ≤ J+1) (θ : ℝ) :
    ‖iteratedDeriv k (fun t => f t-g t) θ‖ ≤ 4*B*h^(p-(k:ℝ)) := by
  rw [hf.sub_jet hg hk, Pi.sub_apply]
  refine (norm_sub_le _ _).trans ((add_le_add (hf.bound hh hk θ)
    (hg.bound hh hk θ)).trans_eq ?_)
  ring

theorem oblique (hc : c < 1/32) {G : Set Plane}
    (hd : ∀ i, 1 ≤ i → i ≤ J → ∀ k ≤ J+1, ∃ B : ℝ, 0 ≤ B ∧
      ProjectionData Φ J i ρ ((i:ℝ)*α+2) B ∧ ProjectionData Ψ J i ρ ((i:ℝ)*α+2) B ∧
      ∀ h ∈ Ioo 0 ρ, ∀ x : Plane, ‖x‖ = 1/3 → c < |x 0| →
        ∀ θ : ℝ, 1/8 ≤ |sin θ| →
          ‖iteratedDeriv k (Φ h i x) θ-iteratedDeriv k (Ψ h i x) θ‖ ≤
            B*h^((i:ℝ)*α+2-(k:ℝ))*h^((J:ℝ)+2)) :
    Oblique J G ρ α Φ Ψ := by
  intro i hi hi' k hk
  obtain ⟨B,hB,hf,hg,he⟩ := hd i hi hi' k hk
  refine ⟨8*B,by positivity,?_⟩
  intro h hh z hz hθ
  have hpos := hh.1
  obtain ⟨hs,ht⟩ := border hz.1
  have hb (x : Plane) (hx : ‖x‖ = 1/3) :
      ‖iteratedDeriv k (Φ h i x) z.1-iteratedDeriv k (Ψ h i x) z.1‖ ≤
        4*B*h^((i:ℝ)*α+2-(k:ℝ))*h^((J:ℝ)+2) := by
    by_cases hx' : |x 0| ≤ c
    · have hv := vertical hc hx hx'
      exact vertical_gain ((hf h hh x hx).2 hv) ((hg h hh x hx).2 hv) hpos hk z.1
    exact (he h hh x hx (lt_of_not_ge hx') z.1 hθ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : B ≤ 4*B) (by positivity)) (by positivity))
  have hle : 4*B*h^((i:ℝ)*α+2-(k:ℝ)) ≤ 8*B*h^((i:ℝ)*α+2-(k:ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  refine ⟨(diff_bound (hf h hh _ ht).1 (hf h hh _ hs).1 hpos hk z.1).trans hle,
    (diff_bound (hg h hh _ ht).1 (hg h hh _ hs).1 hpos hk z.1).trans hle,?_⟩
  unfold endpointJet table
  rw [(hf h hh _ ht).1.sub_jet (hf h hh _ hs).1 hk,
    (hg h hh _ ht).1.sub_jet (hg h hh _ hs).1 hk,Pi.sub_apply,Pi.sub_apply,
    sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ((add_le_add (hb _ ht) (hb _ hs)).trans_eq ?_)
  ring

#print axioms diff_bound
#print axioms oblique
end Helmholtz.P1S5Angular
end
