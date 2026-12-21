import ChartTransfer
import CommonDiskAction

/-! An explicit chart class on the harmonic L² space. Use the physical
disk Weyl action for both real and imaginary parts. The residual is
rapid both in norm and after testing against arbitrarily high degrees.
The two open sets of symbol germs are independent of the chosen cutoff. -/
noncomputable section
open MeasureTheory Set Topology ContinuousLinearMap Filter
open scoped InnerProduct Real ContDiff Classical
namespace Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
open _root_.Helmholtz.Instability.P1Flow P1Flow.Cutoff P1Flow.Emission P1Flow.Model TestSpace Visits
open Helmholtz.Instability.Sphere
variable {ν : Measure Triple} {M : Model ℂ} {a : ℝ} {f : ℂ → Triple}
    {D : Set ℂ} {k : ℕ → ℝ}
set_option maxHeartbeats 2000000

abbrev Sym := ℕ → Slice ℂ × Slice ℂ

def valueAt (s : Sym) (n : ℕ) (x : PhasePt) : ℂ :=
  ((s n).1 x : ℂ) + Complex.I * ((s n).2 x : ℂ)

def packed (A : Op ℂ LocalOp) (p : Transfer ν M a D f) (k : ℕ → ℝ)
    (φ : C(ℂ,ℝ)) (s : Sym) : Family (Waves ν) := fun n =>
  let T := realOp A (scale k n) (s n).1 + Complex.I • realOp A (scale k n) (s n).2
  (p.lift.comp (spatial φ)).comp (T.comp ((spatial φ).comp p.read))

def Supported (M : Model ℂ) (D : Set ℂ) (φ : C(ℂ,ℝ)) (s : Sym) (K : Set PhasePt) :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ D ∧
  IsCompact K ∧ K ⊆ phaseOpen M D ∧
  (∀ x ∈ K, ∀ᶠ z in 𝓝 x.1, φ z = 1) ∧
  SymbolSequence (fun _ => 1) (fun n => (s n).1) ∧
  SymbolSequence (fun _ => 1) (fun n => (s n).2) ∧
  ∀ n x, x ∉ K → valueAt s n x = 0

def SmoothingError (S : SphereChart (Waves ν)) (k : ℕ → ℝ) (R : Family (Waves ν)) :=
  Negligible (scale k) R ∧ ∀ l d : ℕ, ∃ C : ℝ, ∀ n,
    ∀ i j : ℕ, ∀ x ∈ S.D i, ∀ y ∈ S.D j,
    (1+(i:ℝ)+j)^l * ‖inner ℂ (R n x) y‖ ≤ C * scale k n ^ d * ‖x‖ * ‖y‖

variable (A : Op ℂ LocalOp) (p : Transfer ν M a D f) (S : SphereChart (Waves ν)) (k : ℕ → ℝ)

def Represents (Q : Family (Waves ν)) (s : Sym) :=
  ∃ φ K, Supported M D φ s K ∧ SmoothingError S k (Q - packed A p k φ s)

def Germ (Q : Family (Waves ν)) (b : ℂ) : Set PhasePt :=
  {x | ∃ s, Represents A p S k Q s ∧ ∃ V : Set PhasePt, IsOpen V ∧ x ∈ V ∧
    ∀ᶠ n in atTop, ∀ y ∈ V, valueAt s n y = b}

def calculus : MicrolocalClass (Waves ν) where
  admissible Q := Moderate (scale k) Q ∧ ∃ s, Represents A p S k Q s
  support Q := (Germ A p S k Q 0)ᶜ
  core Q := Germ A p S k Q 1

/-- Principal-symbol lower bound on the norm of the difference of
two compact Weyl operators. It only involves quantized test symbols. -/
def PacketBound :=
  ∀ (φ ψ : C(ℂ,ℝ)) (s t : Sym) (K L : Set PhasePt),
    Supported M D φ s K → Supported M D ψ t L →
    ∀ x ∈ phaseOpen M D, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ‖valueAt s n x - valueAt t n x‖ ≤
        ‖packed A p k φ s n - packed A p k ψ t n‖ + ε

theorem germ_open (Q : Family (Waves ν)) (b : ℂ) : IsOpen (Germ A p S k Q b) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨s,hs,V,ho,hx,he⟩
  exact mem_of_superset (ho.mem_nhds hx) (fun y hy => ⟨s,hs,V,ho,hy,he⟩)

theorem carrier {Q : Family (Waves ν)} {φ : C(ℂ,ℝ)} {s : Sym} {K : Set PhasePt}
    (h : Supported M D φ s K) (hr : SmoothingError S k (Q - packed A p k φ s)) :
    (calculus A p S k).support Q ⊆ K := by
  intro x hx
  by_contra he
  exact hx ⟨s,⟨φ,K,h,hr⟩,Kᶜ,h.2.2.2.1.isClosed.isOpen_compl,he,
    Eventually.of_forall fun n y hy => h.2.2.2.2.2.2.2.2 n y hy⟩

theorem confined (Q : Family (Waves ν)) (h : (calculus A p S k).admissible Q) :
    (calculus A p S k).support Q ⊆ phaseOpen M D := by
  obtain ⟨_,s,φ,K,hs,hr⟩ := h
  exact (carrier A p S k hs hr).trans hs.2.2.2.2.1

theorem disjoint_germs (hz : Tendsto (scale k) atTop (𝓝 0)) (low : PacketBound A p k)
    (Q : Family (Waves ν)) : (calculus A p S k).core Q ⊆ (calculus A p S k).support Q := by
  rintro x ⟨s,⟨φ,K,hs,hr⟩,V,_,hx,h1⟩ ⟨t,⟨ψ,L,ht,hu⟩,U,_,hy,h0⟩
  have hK : x ∈ K := by
    by_contra h
    obtain ⟨n,hn⟩ := h1.exists
    exact one_ne_zero ((hn x hx).symm.trans (hs.2.2.2.2.2.2.2.2 n x h))
  have bound := low φ ψ s t K L hs ht x (hs.2.2.2.2.1 hK) (1/4) (by norm_num)
  obtain ⟨B,hB⟩ := hr.1 1
  obtain ⟨C,hC⟩ := hu.1 1
  have hlim : Tendsto (fun n => (B+C)*scale k n) atTop (𝓝 0) := by
    simpa using hz.const_mul (B+C)
  obtain ⟨n,⟨⟨hn,hm⟩,⟨hb,hc⟩⟩,h,h'⟩ := (((h1.and h0).and (hB.and hC)).and
    (bound.and (hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))))).exists
  rw [hn x hx,hm x hy,sub_zero,norm_one] at h
  simp only [Pi.sub_apply,pow_one] at hb hc
  have hh := norm_sub_le_norm_sub_add_norm_sub (packed A p k φ s n) (Q n) (packed A p k ψ t n)
  rw [norm_sub_rev _ (Q n)] at hh
  linarith

theorem exact_symbol (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) {q : Slice ℂ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hd : tsupport q ⊆ phaseOpen M D) :
    ∃ Q, (calculus A p S k).admissible Q ∧ (calculus A p S k).support Q ⊆ tsupport q ∧
      ∀ x, (∀ᶠ y in 𝓝 x, q y = 1) → x ∈ (calculus A p S k).core Q := by
  obtain ⟨φ,hφ,hcφ,hdφ,he⟩ := base_plateau (hc.isCompact.image continuous_fst)
    p.round.region (by rintro _ ⟨x,hx,rfl⟩; exact (hd hx).1)
  let s : Sym := fun _ => (q,0)
  have hv (n x) : valueAt s n x = (q x : ℂ) := by simp [s,valueAt]
  have hs : Supported M D φ s (tsupport q) := by
    refine ⟨hφ,hcφ,hdφ,hc.isCompact,hd,fun x hx => he _ ⟨x,hx,rfl⟩,
      smooth_sequence hq hc,smooth_sequence (a:=(0 : Slice ℂ)) contDiff_const
        (HasCompactSupport.intro isCompact_empty (fun _ _ => rfl)),?_⟩
    intro n x hx
    rw [hv,image_eq_zero_of_notMem_tsupport hx,Complex.ofReal_zero]
  let Q := packed A p k φ s
  have hr : SmoothingError S k (Q - packed A p k φ s) := by
    change SmoothingError S k (Q-Q)
    rw [sub_self]
    constructor
    · exact fun d => ⟨0,Eventually.of_forall fun n => by simp⟩
    exact fun l d => ⟨0,fun n i j x _ y _ => by simp⟩
  refine ⟨Q,⟨?_,s,φ,_,hs,hr⟩,carrier A p S k hs hr,?_⟩
  · obtain ⟨C,hC⟩ := hA _ hp hz _ (smooth_sequence hq hc)
    let B := p.lift.comp (spatial φ)
    let J := (spatial φ).comp p.read
    refine ⟨0,‖B‖ * (|C| * ‖J‖),by positivity,?_⟩
    filter_upwards [hC] with n hn
    simp only [Q,packed,s,map_zero,smul_zero,add_zero,pow_zero,inv_one,mul_one]
    exact (B.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((realOp A (scale k n) q).opNorm_comp_le J).trans
        (mul_le_mul_of_nonneg_right (hn.trans (le_abs_self _)) (norm_nonneg _))) (norm_nonneg _))
  intro x hx
  obtain ⟨V,hV,ho,hx'⟩ := mem_nhds_iff.mp hx
  exact ⟨s,⟨φ,_,hs,hr⟩,V,ho,hx',Eventually.of_forall fun n y hy =>
    (hv n y).trans (by rw [show q y = 1 from hV hy,Complex.ofReal_one])⟩

theorem symbols (hA : ZeroEstimate A) (hp : ∀ n, 0 < scale k n)
    (hz : Tendsto (scale k) atTop (𝓝 0)) (low : PacketBound A p k) :
    ChartSymbols M D k (calculus A p S k) := by
  refine ⟨?_,fun Q _ => disjoint_germs A p S k hz low Q,fun Q _ => germ_open A p S k Q 1,
    fun _ h => h.1,fun _ => exact_symbol A p S k hA hp hz⟩
  rintro Q ⟨_,s,φ,K,h,hr⟩
  exact h.2.2.2.1.of_isClosed_subset (germ_open A p S k Q 0).isClosed_compl
    (carrier A p S k h hr)

#print axioms symbols
end Helmholtz.Instability.P1HS.Cone.WFC1.RigidStrip.Surface.DiskClass
end
