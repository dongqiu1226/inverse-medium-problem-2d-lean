import FinishCrossSphereHS
import WFC2FinishLens

/-! main.tex, Lemmas 6.2 and 6.3, class C.
Make the real supremum over the continuous frequency window explicit.
Take all constants before changing the angular basis. Use a common
polynomial exponent for every derivative through a prescribed order. -/
noncomputable section
open MeasureTheory ContinuousLinearMap Filter Set
open scoped InnerProduct Real Topology
namespace Helmholtz.Instability.P1HS.Cone.Manuscript
open P1Flow P1Flow.Cutoff P1Flow.Model TestSpace Strip
local instance : Fact (0 < 2 * π) := ⟨by positivity⟩
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048

variable {ι : Type} (a : HilbertBasis ι ℂ (Waves arc))
    (M : Model ℂ) (F : ℝ → DiskOp)

/-- main.tex 2298–2304. A single C and threshold work for every odd
order in range and every Hilbert basis of the angular space. -/
def OddWindow (R : ℕ) : Prop :=
  ∀ J : ℕ, 3 ≤ J → ∀ A : ℝ, 0 < A →
    ∃ C N₀ : ℝ, 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ d : ℕ, 1 ≤ d → d < 2*R → d%2 = 1 →
    ∀ {κ : Type} (c : HilbertBasis κ ℂ (Waves arc)),
    let I := Icc (N^2) (N^J)
    let S := commonScatter M F N
    let X := angleDisplacement c M F N
    let size := fun k => hsSize c (iteratedDeriv d (S k) 0)
    (∀ k ∈ I, ContDiffAt ℝ d (X k) 0 ∧ ContDiffAt ℝ d (S k) 0 ∧
      includeHS c (iteratedDeriv d (X k) 0) = iteratedDeriv d (S k) 0 ∧
      HasSum (fun j => ‖iteratedDeriv d (S k) 0 (c j)‖^2) (‖iteratedDeriv d (X k) 0‖^2) ∧
      size k = ‖iteratedDeriv d (X k) 0‖) ∧
    BddAbove (size '' I) ∧ sSup (size '' I) ≤ C*N^(-A)

theorem odd_window {R : ℕ} (bg : M.Background) (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hf : ∀ k : ℝ, 1 ≤ k → GPSDirect k⁻¹ (F k))
    (h : OddVariationsGoal R (commonScatter M F) (includeHS (Y:=Waves arc) a)) :
    OddWindow M F R := by
  obtain ⟨N₁,hN₁,profile⟩ := M.profile_margin bg hb
  intro J hJ A hA
  obtain ⟨C,N₀,hC,hN₀,H⟩ := h J hJ A hA
  refine ⟨C,max N₀ N₁,hC,hN₀.trans (le_max_left _ _),?_⟩
  intro N hn d hd hdR hodd κ c
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have hN := hN₁.trans hn₁
  have hN' := zero_lt_one.trans_le hN
  have hz := opened_mem N 0 hN (by rw [abs_zero]; positivity)
  have hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u) :=
    fun u hu => profile N hn₁ u hu.le
  let I := Icc (N^2) (N^J)
  let S := commonScatter M F N
  let size := fun k => hsSize c (iteratedDeriv d (S k) 0)
  have hne : I.Nonempty :=
    nonempty_Icc.mpr (pow_le_pow_right₀ hN (by omega : 2 ≤ J))
  have hsup : C*N^(-A) ∈ upperBounds (size '' I) := by
    rintro _ ⟨k,hk,rfl⟩
    obtain ⟨v,hv',hsmall⟩ := H N hn₀ k hk d hd hdR hodd
    exact (transfer_energy a c hv').2.1.le.trans hsmall
  refine ⟨?_,⟨_,hsup⟩,csSup_le (hne.image size) hsup⟩
  intro k hk
  have hk' : 1 ≤ k := (one_le_pow₀ hN).trans hk.1
  obtain ⟨hx,hs,he⟩ := displacement_jet c M F N k hk' (hf k hk') hv 0 hz d hd
  obtain ⟨v,hv',_⟩ := H N hn₀ k hk d hd hdR hodd
  obtain ⟨henergy,hsize,_⟩ := identify_size a c hv' he
  exact ⟨hx,hs,he,henergy,hsize⟩

/-- One derivative in the full slab and the two physical formulas
for the very same HS vector. -/
def GeneratorSlice (m L : ℕ) (C N k b : ℝ) : Prop :=
  ∀ {κ : Type} (c : HilbertBasis κ ℂ (Waves arc)),
    let S := commonScatter M F N k
    let D := (fun t => star (S t)) * deriv S
    let G := commonGenerator c M F N k
    let V := iteratedDeriv m G b
    ContDiffAt ℝ m G b ∧ ContDiffAt ℝ m D b ∧
    ContDiffAt ℝ m (fieldGenerator M F N k) b ∧
    includeHS c V = iteratedDeriv m D b ∧
    includeHS c V = iteratedDeriv m (fieldGenerator M F N k) b ∧
    HasSum (fun j => ‖iteratedDeriv m D b (c j)‖^2) (‖V‖^2) ∧
    hsSize c (iteratedDeriv m D b) = ‖V‖ ∧
    ‖V‖ ≤ C * k^(3/2 : ℝ) * N^L

theorem generator_slice {B : ℂ → ℂ} (bg : M.Background)
    (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (h : LogarithmicBound a F M) (m : ℕ) :
    ∃ (L : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ N : ℝ, N₀ ≤ N → ∀ k : ℝ, 1 ≤ k → ∀ b : ℝ, |b| ≤ (N^3)⁻¹ →
      GeneratorSlice M F m L C N k b := by
  obtain ⟨N₁,hN₁,profile⟩ := M.profile_margin bg hb
  obtain ⟨L,C,N₀,hC,hN₀,H⟩ := h 1 m
  refine ⟨L,C,max N₀ N₁,hC,hN₀.trans (le_max_left _ _),?_⟩
  intro N hn k hk b hβ κ c
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have hv : ∀ u ∈ opened N, GPSProfile (M.profileV N u) :=
    fun u h => profile N hn₁ u h.le
  obtain ⟨hsmall,hD,_⟩ := H N hn₀ k (max_le hk hk) b hβ
  obtain ⟨hG,hD',hP,hj₁,hj₂⟩ := generator_jet c M F N k hk hj hu
    (hf k hk).1 (hf k hk).2 hv b (opened_mem N b (hN₁.trans hn₁) hβ) m
  obtain ⟨henergy,hsize,he⟩ := identify_size a c hD hj₁
  exact ⟨hG,hD',hP,hj₁,hj₂,henergy,hsize,he.le.trans hsmall⟩

theorem slice_mono {m L L' : ℕ} {C C' N k b : ℝ} (hN : 1 ≤ N) (hk : 1 ≤ k)
    (hC : 0 < C) (hc : C ≤ C') (hL : L ≤ L')
    (h : GeneratorSlice M F m L C N k b) :
    GeneratorSlice M F m L' C' N k b := by
  intro κ c
  obtain ⟨hG,hD,hP,hj₁,hj₂,henergy,hsize,hsmall⟩ := h c
  have hk' := zero_lt_one.trans_le hk
  have hN' := zero_lt_one.trans_le hN
  have hC' := hC.trans_le hc
  refine ⟨hG,hD,hP,hj₁,hj₂,henergy,hsize,hsmall.trans ?_⟩
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
    (pow_le_pow_right₀ hN hL) (by positivity) (by positivity)

/-- main.tex 2511–2517. The common exponent and constants are fixed
before the lower endpoint, N, k, b, and the individual order j ≤ m.
There is no upper frequency cutoff in this proposition. -/
def GeneratorRange : Prop :=
  ∀ m : ℕ, ∃ (L : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ kMin N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k →
    ∀ b : ℝ, |b| ≤ (N^3)⁻¹ → ∀ j : ℕ, j ≤ m →
      GeneratorSlice M F j L C N k b

theorem generator_range {B : ℂ → ℂ} (bg : M.Background)
    (hb : ∀ z, M.r z ≠ 0 → ‖z‖ ≤ 1/2)
    (hj : Normalized B) (hu : Fundamental B)
    (hf : ∀ k : ℝ, 1 ≤ k →
      Represents area (F k) (radial coordinates k⁻¹ B) ∧ GPSDirect k⁻¹ (F k))
    (h : LogarithmicBound a F M) : GeneratorRange M F := by
  have single := generator_slice a M F bg hb hj hu hf h
  intro m
  induction m with
  | zero =>
    obtain ⟨L,C,N₀,hC,hN₀,H⟩ := single 0
    refine ⟨L,C,N₀,hC,hN₀,?_⟩
    intro kMin N hn k hk b hβ j hj' κ c
    have : j = 0 := by omega
    subst j
    exact H N hn k ((le_max_left _ _).trans hk) b hβ c
  | succ m ih =>
    obtain ⟨L,C,N₀,hC,hN₀,H⟩ := ih
    obtain ⟨L',C',N₁,hC',_,H'⟩ := single (m+1)
    refine ⟨max L L',max C C',max N₀ N₁,hC.trans_le (le_max_left _ _),
      hN₀.trans (le_max_left _ _),?_⟩
    intro kMin N hn k hk b hβ j hj' κ c
    obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
    have hN := hN₀.trans hn₀
    have hk' := (le_max_left _ _).trans hk
    by_cases hm : j ≤ m
    · exact slice_mono M F hN hk' hC (le_max_left _ _) (le_max_left _ _)
        (H kMin N hn₀ k hk b hβ j hm) c
    have : j = m+1 := by omega
    subst j
    exact slice_mono M F hN hk' hC' (le_max_right _ _) (le_max_right _ _)
      (H' N hn₁ k hk' b hβ) c

/-- main.tex (derivative), in operator notation.  The exponent is
chosen before the real lower endpoint.  The same column sum certifies
the finite HS norm of the actual m-th derivative of S* ∂S. -/
theorem GeneratorRange.physical_bound (h : GeneratorRange M F) (m : ℕ) :
    ∃ (L : ℕ) (C N₀ : ℝ), 0 < C ∧ 1 ≤ N₀ ∧
    ∀ kMin N : ℝ, N₀ ≤ N → ∀ k : ℝ, max 1 kMin ≤ k →
    ∀ b : ℝ, |b| ≤ N^(-(3:ℝ)) →
    ∀ {κ : Type} (c : HilbertBasis κ ℂ (Waves arc)),
      let S := commonScatter M F N k
      let D := (fun t => star (S t)) * deriv S
      let T := iteratedDeriv m D b
      ContDiffAt ℝ m D b ∧ T = iteratedDeriv m (fieldGenerator M F N k) b ∧
        HasSum (fun j => ‖T (c j)‖^2) (hsSize c T ^ 2) ∧
        hsSize c T ≤ C * k^(3/2 : ℝ) * N^L := by
  obtain ⟨L,C,N₀,hC,hN₀,H⟩ := h m
  refine ⟨L,C,N₀,hC,hN₀,?_⟩
  intro kMin N hn k hk b hb κ c
  have hN := zero_lt_one.trans_le (hN₀.trans hn)
  have hc : N^(-(3:ℝ)) = (N^3)⁻¹ := by
    have hc' : N^(3:ℝ) = N^3 := by simpa using Real.rpow_natCast N 3
    rw [Real.rpow_neg hN.le,hc']
  obtain ⟨_,hD,_,hj₁,hj₂,henergy,hsize,hsmall⟩ :=
    H kMin N hn k hk b (hb.trans_eq hc) m le_rfl c
  refine ⟨hD,hj₁.symm.trans hj₂,?_,hsize.le.trans hsmall⟩
  exact hsize.symm ▸ henergy

#print axioms OddWindow
#print axioms odd_window
#print axioms GeneratorSlice
#print axioms generator_slice
#print axioms slice_mono
#print axioms GeneratorRange
#print axioms generator_range
#print axioms GeneratorRange.physical_bound
end Helmholtz.Instability.P1HS.Cone.Manuscript
end
