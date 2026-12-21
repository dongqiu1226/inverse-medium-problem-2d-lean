import LocalizedChordProof
import BornPairEstimate

noncomputable section
namespace Helmholtz.P1S5Flow.Perturb
open Helmholtz.Data Set MeasureTheory Filter
open Helmholtz.Concentration.P1S5Geometry
open scoped Real

/-- Uniform over the whole small ball. In particular no bound depends
on which representative of the signed perturbation was used. -/
theorem localized_sizes {l : ℕ} {β ε : ℝ}
    (hm : 5 ≤ (l:ℝ)+β) (hb : 0 < β) (hv : β ≤ 1) (he : 0 < ε) :
    ∃ A b : ℝ, 0 < A ∧ 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
      ∀ N : ℝ, 1 ≤ N → ∀ u v : Helmholtz.Data.Medium,
        u.n = signed (localized N) N a ((l:ℝ)+β) →
        v.n = signed (localized N) N (-a) ((l:ℝ)+β) →
        max (twoSize u) (twoSize v) ≤ A*a*N^(2-((l:ℝ)+β)) := by
  obtain ⟨A,hA,H⟩ := profile_scales (l+1)
  refine ⟨3*A,allowedAmplitude l ε A,by positivity,allowedAmplitude_pos l he hA,?_⟩
  intro a ha hu N hn u v h₁ h₂
  have hl : 2 ≤ l := by exact_mod_cast (by linarith : (2:ℝ) ≤ l)
  have hp := zero_lt_one.trans_le hn
  obtain ⟨x,_,y,_,hx,hy,hs,_⟩ := (H N hn).2.signed_pair (localized_support hn)
    (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hn) hA ha hu hb hv hl
  have hpow (t : ℝ) : (N⁻¹)^t = N^(-t) := by rw [Real.inv_rpow hp.le,Real.rpow_neg hp.le]
  rw [hpow] at hx hy hs
  have ux : u.n = x.n := h₁.trans hx.symm
  have vy : v.n = y.n := h₂.trans hy.symm
  unfold twoSize
  rw [ux,vy,mul_assoc (3:ℝ) A a,mul_comm A a,← neg_sub ((l:ℝ)+β) 2]
  exact hs

/-- Only a ray variation error is required on the upper side of the
localized profile. The envelope, chord length and small support area
are derived on the actual boundary measure. -/
theorem localized_field {F : Forward} {S : Set Helmholtz.Data.Medium} {B N m a C K : ℝ}
    (hB : 0 < B) (hn : 1 ≤ N) (ha : 0 < a)
    (cost : 128*π^2*B ≤ C^2)
    (size : ∀ u v : Helmholtz.Data.Medium, u.n = signed (localized N) N a m →
      v.n = signed (localized N) N (-a) m →
      max (twoSize u) (twoSize v) ≤ C*a*N^(2-m))
    (data : ∀ u ∈ S, ∀ v ∈ S, u.n = signed (localized N) N a m →
      v.n = signed (localized N) N (-a) m →
      (∀ k ∈ Helmholtz.Data.band K, K ≤ N^((m+1+1)/2) →
        Nonempty (BornFields F u v m 1 a C k N)) ∧
      (N^((m+1+1)/2) < K → ∃ D : ℝ, 0 ≤ D ∧
        2*D^2*(observedMeasure B).real univ ≤ C^2 ∧
        ∀ᵐ x ∂observedMeasure B, |(arcDistance B u x - arcDistance B v x) -
          chordTerm B N m a (localized N) x| ≤ D*N^(2-2*m))) :
    FieldAndChord F S (localized N) B m 1 a C K N := by
  intro u hu v hv h₁ h₂ k hk
  obtain ⟨lo,hi⟩ := data u hu v hv h₁ h₂
  refine ⟨lo k hk,?_⟩
  intro large
  obtain ⟨D,hD,hC,shift⟩ := hi large
  exact ⟨localizedProfile hB (zero_lt_one.trans_le hn) ha hD
    (size u v h₁ h₂) shift cost hC⟩

end Helmholtz.P1S5Flow.Perturb
end
