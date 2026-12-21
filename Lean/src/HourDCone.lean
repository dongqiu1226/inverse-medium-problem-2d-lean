import HourDPackets
import WaBilinear

/-!
The free exterior error in Lemma 4.3 at arbitrary order. The costs
of integrating the compact frequency packet and of applying the
weighted free kernel are charged separately. Both estimates use the
very same cutoff source with no differentiability imposed on the
incoming L² vector.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Real Topology ComplexConjugate
namespace Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
open Helmholtz.Radial (Profile)
open Helmholtz.Paper.Window (coneSymbol conePacket radialH HankelProfile packet_bound)
open Helmholtz.Paper.WKB (DivergenceRule)
open Helmholtz.HourD (ClassicalFacts)
open Helmholtz.WaveWindow.Control (star_value star_size)
open Helmholtz.WaveWindow.FirstWave.CommonDisk (ball mem_ball)

variable {H : Profile} {h E a b S L r B A N : ℝ} {u : Plane × Plane → ℂ}
    {F : ℝ → ℂ} {f z : Signal}

def coneSplit (u : Plane × Plane → ℂ) (L h A N : ℝ) (f z : Signal) : Prop :=
  ∃ (α : Plane → ℂ) (v : Signal), Integrable α ∧ Measurable α ∧
    (∫ η, ‖α η‖) ≤ A*h⁻¹*‖f‖ ∧ ‖v‖ ≤ A*h^(N+5/2)*‖f‖ ∧
    ∀ᵐ y : Plane, z y = superpose u h α y + (decayWeight L y:ℂ)*v y

theorem coneSplit.tail (hu : coneSymbol r B 1 u) (hl : 1/2 < L)
    (hd : coneSplit u L h A N f z) : weightedTail z := by
  obtain ⟨α,v,_,_,_,_,he⟩ := hd
  refine ⟨L,B,star v,hl,?_⟩
  filter_upwards [he,star_value v] with y hy hv h
  rw [hy,superpose_zero hu _ α h.le,zero_add,hv,starRingEnd_self_apply]

theorem cone_cost (hh : 0 < h) (N A C D : ℝ) (f : Signal) :
    C*h^(N+2)*(A*h⁻¹*‖f‖) + D*h^(-3/2:ℝ)*(A*h^(N+5/2)*‖f‖) =
      (C+D)*A*h^N*h*‖f‖ := by
  have h₁ : h^(N+2)*h⁻¹ = h^N*h := by
    rw [← Real.rpow_neg_one,← Real.rpow_add hh,show N+2+-1 = N+1 by ring,
      Real.rpow_add hh,Real.rpow_one]
  have h₂ : h^(-3/2:ℝ)*h^(N+5/2) = h^N*h := by
    rw [← Real.rpow_add hh,show -3/2+(N+5/2) = N+1 by ring,Real.rpow_add hh,Real.rpow_one]
  calc
    _ = C*A*(h^(N+2)*h⁻¹)*‖f‖ + D*A*(h^(-3/2:ℝ)*h^(N+5/2))*‖f‖ := by ring
    _ = _ := by rw [h₁,h₂]; ring

theorem cone_free (c : ClassicalFacts H) (hd : DivergenceRule)
    (hf : HankelProfile 1 (H 0) F) (hu : coneSymbol r B 1 u)
    (hs : 0 ≤ S) (hr : S < r) (hB : 0 < B) (hL : 1/2 < L)
    (ha : 0 < a) (b : ℝ) (hA : 0 ≤ A) (hn : 0 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ E ∈ Icc (a^2) (b^2),
      ∀ f z : Signal, coneSplit u L h A N f z →
        freeSmall H S (Real.sqrt E/h) h (K*h^N) f z := by
  obtain ⟨C,hC,hmain⟩ := packet_bound hd (abs_one : |(1:ℝ)| = 1) hr
    (sq_pos_of_pos ha) hf hu (b^2) (show 0 < N+2 by linarith)
  obtain ⟨D,hD,hres⟩ := actual_weight c ha hs hL
  refine ⟨b^2*((C+D)*A),by positivity,?_⟩
  intro h hh E hE f z hz
  refine ⟨hz.tail hu hL,?_⟩
  intro x hx
  have hx' := (mem_ball.mp hx).le
  have hp := hh.1
  have he := (sq_pos_of_pos ha).trans_le hE.1
  have hae : a ≤ Real.sqrt E := (Real.le_sqrt ha.le he.le).mpr hE.1
  obtain ⟨α,v,hi,hm,hmass,hv,heq⟩ := hz
  obtain ⟨hj,hg⟩ := packet_superposition c hp he hB hu hi hm x (hmain h hh E hE x hx')
  obtain ⟨w,hw,hW⟩ := hres h hp E hae x hx'
  let e (y : Plane) := (decayWeight L y:ℂ)*v y
  have he' : weightedSource L e (star v) := by
    filter_upwards [star_value v] with y hy
    simp [hy,e]
  obtain ⟨hi',ht⟩ := transfer_weighted he'
    (G := radialH (H 0) E h) (σ := 1) (x := x) hw hW
  rw [star_size] at ht
  let G := radialH (H 0) E h
  have heq' : freeAction h 1 G z x =
      freeAction h 1 G (superpose u h α) x + freeAction h 1 G e x := by
    erw [freeAction,freeAction,freeAction,← integral_add hj hi']
    apply integral_congr_ae
    filter_upwards [heq] with y hy
    rw [hy,mul_add]
    rfl
  rw [out_field hp he.le,heq',norm_mul,Complex.norm_real,Real.norm_of_nonneg he.le]
  refine (mul_le_mul hE.2 (norm_add_le _ _) (norm_nonneg _) (sq_nonneg _)).trans ?_
  have hh₁ := hg.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  have hh₂ := ht.trans (mul_le_mul_of_nonneg_left hv (by positivity))
  exact (mul_le_mul_of_nonneg_left (add_le_add hh₁ hh₂) (sq_nonneg _)).trans_eq
    (by rw [cone_cost hp]; ring)

theorem return_from_cone (c : ClassicalFacts H) (hd : DivergenceRule)
    (hf : HankelProfile 1 (H 0) F) (hu : coneSymbol r B 1 u)
    (hs : 0 ≤ S) (hr : S < r) (hB : 0 < B) (hL : 1/2 < L)
    (ha : 0 < a) (b : ℝ) (hA : 0 ≤ A) (hn : 0 ≤ N) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ {m : Plane → ℝ} (w : Weights m) (U : ℝ → Op) (Q : Op) (ω : ℝ → ℝ) (T : ℝ),
      (∀ E ∈ Icc (a^2) (b^2), ∀ f : Signal, (∀ᵐ y : Plane, y ∉ ball S → f y = 0) →
        coneSplit u L h A N f (remainderSource w U Q ω h E T f)) →
      freeReturn H w U Q ω a b h T S (K*h^N) := by
  obtain ⟨K,hk,h⟩ := cone_free c hd hf hu hs hr hB hL ha b hA hn
  exact ⟨K,hk,fun s hs _ _ _ _ _ _ hd E he f hf => h s hs E he _ _ (hd E he f hf)⟩

#print axioms cone_cost
#print axioms cone_free
#print axioms return_from_cone
end Helmholtz.Nontrapping.WindowCommutators.Stone.Sc
end
