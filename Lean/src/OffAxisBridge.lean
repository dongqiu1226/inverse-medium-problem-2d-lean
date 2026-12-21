import StripAssembly
import WFC1Off

/- Section 6.2, lines 2345–2388. Polynomial bookkeeping before
the odd-mode elimination. Only local equations on the nonzero
modes are supplied. No measured readout estimate is assumed. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct ComplexConjugate Real Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1
open P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Patch Helmholtz.Instability.Patch.WFC1
open Helmholtz.Instability.Strip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩

open P1Off in
def LocalModes (M : Model ℂ) (N k : ℝ) (F : DiskOp) (x : Angle)
    (u : Waves area) (n : ℕ) (ε : ℝ) : Prop :=
  ∃ (P : P1Off.Op (Waves area))
    (solve : ℤ → P1Off.Op (Waves area) → P1Off.Op (Waves area)),
    let G := (R M F).restrictScalars ℝ
    let C := probeAt M k F x
    let p := harmonic M N
    let q := harmonic M (-N)
    let L := effective p q solve
    (∀ a, solve a 0 = 0) ∧
    (∀ j ≤ n, P (G (source G L u j)) = source G L u j) ∧
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ‖solve a (rhs p q solve j a) (P u)‖ ≤ ε) ∧
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ v,
      G (P (solve a (rhs p q solve j a) v)) = solve a (rhs p q solve j a) v) ∧
    (∀ j ≤ n, ∀ a ∈ band (j+1), a ≠ 0 → ∀ v, C (P (solve a (rhs p q solve j a) v)) = 0) ∧
    ∀ j ≤ n, ∀ i ≤ j, ∀ a ∈ band (i+1), a ≠ 0 →
      ‖modal_error P p q solve i a (series G L u (j-i))‖ ≤ ε

def modeLoss (r J : ℕ) := 4+(3*J+2)*(2*r)

theorem absorb_modes {N a : ℝ} {n r J : ℕ} (hn : n+1 < 2*r)
    (hN : 1 ≤ N) (hbig : 4*(r:ℝ)+4 ≤ N) :
    let K := N^(3*J+2)
    let ε := N^(-(a+modeLoss r J) : ℝ)
    ((n:ℝ)+1)*K^(n+1)*(((n:ℝ)+1)*((2*(n:ℝ)+3)*ε)+(2*(n:ℝ)+3)*ε) ≤ N^(-a) := by
  intro K ε
  have hp := zero_lt_one.trans_le hN
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hnr : (n:ℝ)+1 < 2*(r:ℝ) := by exact_mod_cast hn
  have hu : (n:ℝ)+1 ≤ N := by linarith
  have hv : 2*(n:ℝ)+3 ≤ N := by linarith
  have hw : (n:ℝ)+2 ≤ N := by linarith
  have hK : 1 ≤ K := one_le_pow₀ hN
  calc
    _ = ((n:ℝ)+1)*K^(n+1)*(((n:ℝ)+2)*((2*(n:ℝ)+3)*ε)) := by ring
    _ ≤ N*K^(2*r)*(N*(N*ε)) := by gcongr <;> first | assumption | omega | positivity
    _ ≤ N^(modeLoss r J)*ε := by
      unfold modeLoss K
      rw [pow_add N 4, pow_mul N (3*J+2) (2*r)]
      calc
        _ = N^3 * (N^(3*J+2))^(2*r) * ε := by ring
        _ ≤ _ := by exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN (by decide : 3 ≤ 4)) (by positivity : 0 ≤ (N^(3*J+2))^(2*r))) hε
    _ = _ := by
      unfold ε
      rw [← Real.rpow_natCast,← Real.rpow_add hp]
      congr 1
      ring

variable {r p : ℕ} (h : LensData r p) (F : ℝ → DiskOp)
    (A : Op ℂ LocalOp) (q : Bool → Slice ℂ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def Elimination : Prop :=
  let M := diskModel h.model
  ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a → ∀ᶠ N : ℝ in atTop,
    ∀ k ∈ Icc (N^2) (N^J), ∀ x y, ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      LocalModes M N k (F k) x (offAxis M k (F k) A (q false) (q true) y) n (N^(-a))

theorem off_axis_decay (gps : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k))
    (localModes : Elimination h F A q) (J : ℕ) (hJ : 3 ≤ J) (a : ℝ) (ha : 0 < a) :
    let M := diskModel h.model
    ∀ᶠ N : ℝ in atTop, ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
      ∀ n : ℕ, (n+1)%2=1 → n+1 < 2*r →
      ‖readTerm M N k (F k) n x (offAxis M k (F k) A (q false) (q true) y)‖ ≤ N^(-a) := by
  intro M
  obtain ⟨bg,hb,_⟩ := disk_margin h
  obtain ⟨C,hC,bound⟩ := uniform_bounds M bg hb (fun _ => M) r gamma
  obtain ⟨D,hD,mult⟩ := fixed_bound M
  filter_upwards [localModes J hJ (a+modeLoss r J) (by positivity),
    eventually_ge_atTop (93:ℝ),eventually_ge_atTop C,eventually_ge_atTop D,
    eventually_ge_atTop (4*(r:ℝ)+4)] with N hlocal h93 hc hd hbig
  intro k hk x y n ho hn
  have hN : 1 ≤ N := by linarith
  have hk₁ := (one_le_pow₀ hN).trans hk.1
  have hp := zero_lt_one.trans_le hk₁
  have hg := gps k hk₁
  have hr := (background_eq M bg hb (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hk₁) hg).2
  rw [inv_inv] at hr
  let G := (R M (F k)).restrictScalars ℝ
  let Q := pert M N
  let B := probeAt M k (F k) x
  let L := N * (N^J)^3
  have hL : 0 ≤ L := by unfold L; positivity
  have hG : ‖G‖ ≤ L := by
    unfold G
    rw [norm_restrictScalars]
    exact hr.trans (mul_le_mul h93 ((show k ≤ k^3 from le_self_pow₀ hk₁ (by decide)).trans
      (pow_le_pow_left₀ hp.le hk.2 3)) hp.le (zero_le_one.trans hN))
  have hB : ‖B‖ ≤ L := ((bound k hk₁ (F k) hg).1 (x+az π)).trans
    (mul_le_mul hc (pow_le_pow_left₀ hp.le hk.2 3) (by positivity) (zero_le_one.trans hN))
  have hQ : ‖Q‖ ≤ N := by
    unfold Q pert
    rw [norm_restrictScalars]
    exact (mult N).trans hd
  have he : L*N = N^(3*J+2) := by
    unfold L
    rw [← pow_mul, Nat.mul_comm J 3, pow_add]
    ring
  have hK : 1 ≤ L*N := by rw [he]; exact one_le_pow₀ hN
  obtain ⟨P,solve,hs,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := hlocal k hk x y n ho hn
  refine (off_mode_bound M N k (F k) x _ n ho P solve hK
    (by positivity : 0 ≤ N^(-(a+modeLoss r J):ℝ)) (by positivity : 0 ≤ N^(-(a+modeLoss r J):ℝ))
    hs (hG.trans (le_mul_of_one_le_right hL hN))
    ((opNorm_comp_le G Q).trans (mul_le_mul hG hQ (norm_nonneg _) hL))
    (hB.trans (le_mul_of_one_le_right hL hN))
    ((opNorm_comp_le B Q).trans (mul_le_mul hB hQ (norm_nonneg _) hL))
    hs₁ hs₂ hs₃ hs₄ hs₅).trans ?_
  rw [he]
  exact absorb_modes (J:=J) hn hN hbig

theorem strips_of_modes (S : SphereChart E) (lee : LeeFlow (Phase ℂ))
    (gps : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k))
    (hp : LocalPrinciple A lee) (hL : Localization A)
    (h₁ : InteriorRegularity) (h₂ : GreenTesting) (h₃ : GradientPlancherel)
    (strips : ∀ J : ℕ, 3 ≤ J → ∀ rev, StripInputs h F A q J rev)
    (localModes : Elimination h F A q)
    (far : ∀ J : ℕ, 3 ≤ J → ∀ a : ℝ, 0 < a →
      ∃ D N₀ : ℝ, 0 < D ∧ 1 ≤ N₀ ∧
      ∀ N : ℝ, N₀ ≤ N → ∀ k ∈ Icc (N^2) (N^J), ∀ x y,
      ∀ n : ℕ, (n+1)%2 = 1 → n+1 < 2*r →
      ∀ rev, DistantPieces h F A q S N k x y n rev (D*N^(-a))) :
    StripRealization h F A q S lee := by
  refine ⟨hp,hL,h₁,h₂,h₃,strips,?_⟩
  intro J hJ a ha
  obtain ⟨D,N₀,hD,h₀,H⟩ := far J hJ a ha
  obtain ⟨T,hT⟩ := eventually_atTop.1 (off_axis_decay h F A q gps localModes J hJ
    (a+1) (by linarith))
  refine ⟨D,max N₀ (max T D⁻¹),hD,h₀.trans (le_max_left _ _),?_⟩
  intro N hN k hk x y n ho hn
  obtain ⟨hl,hh⟩ := max_le_iff.mp hN
  obtain ⟨ht,hd⟩ := max_le_iff.mp hh
  have hpos := zero_lt_one.trans_le (h₀.trans hl)
  refine ⟨(hT N ht k hk x y n ho hn).trans ?_,H N hl k hk x y n ho hn⟩
  have hi : N⁻¹ ≤ D := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hD) hd
  rw [show -(a+1) = -a + (-1) by ring,Real.rpow_add hpos,Real.rpow_neg_one,mul_comm]
  exact mul_le_mul_of_nonneg_right hi (by positivity)

end Helmholtz.Instability.P1HS.Cone.WFC1
end
