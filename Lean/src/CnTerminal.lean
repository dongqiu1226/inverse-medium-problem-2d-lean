import CnSweep

/-!
Appendix A, lines 2737–2738 and 2811–2813. Even the weaker
finite-singularity assertion that some regular curves have
arbitrarily small diameter suffices. The common terminal point
and the time-closed domains are constructed rather than included
as inputs to the shrinking theorem.
-/
noncomputable section
open Set Filter
open scoped Topology
open Helmholtz.Concentration Helmholtz.Concentration.Virial
namespace Helmholtz.Concentration.Shortening.Rounding.Evolution

def smallDiameter (Y : Family) (E : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t ∈ Ico 0 E, ∀ u v, ‖Y t u - Y t v‖ ≤ ε

def terminal (φ : Levels) (p : Plane) (E : ℝ) : Domains :=
  fun t => if t = E then {p} else slice φ t

def rising (E : ℝ) (j : ℕ) := E - E*accuracy j

variable {Y : Family} {φ : Levels} {E t s : ℝ} {p x : Plane}

theorem rising_mem (hE : 0 < E) (j : ℕ) : rising E j ∈ Ico 0 E := by
  have h₀ : accuracy j ≤ 1 := by
    unfold accuracy
    rw [← one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by simp)
  exact ⟨sub_nonneg.mpr (mul_le_of_le_one_right hE.le h₀),
    sub_lt_self _ (mul_pos hE (accuracy_pos j))⟩

theorem rising_limit (E : ℝ) : Tendsto (rising E) atTop (𝓝 E) := by
  have h := (tendsto_const_nhds (x := E)).sub (accuracy_zero.const_mul E)
  simpa only [rising,mul_zero,sub_zero] using! h

theorem Defining.center_exists (h : Defining (Ico 0 E) Y φ)
    (ho : Ordered (Ico 0 E) φ) (hE : 0 < E) :
    ∃ p : Plane, ∀ t ∈ Ico 0 E, p ∈ slice φ t := by
  have hz : 0 ∈ Ico 0 E := ⟨le_rfl,hE⟩
  let z := fun j => Y (rising E j) 0
  have fall (j) (t : ℝ) (ht : t ∈ Ico 0 E) (hle : t ≤ rising E j) : z j ∈ slice φ t := by
    have h₀ := rising_mem hE j
    have hx : z j ∈ slice φ (rising E j) :=
      ((h.trace _ h₀ _).mpr ⟨0,rfl⟩).le
    rcases hle.eq_or_lt with he | he
    · rwa [he]
    · exact interior_subset (ho t ht _ h₀ he hx)
  have hx (j) : z j ∈ slice φ 0 := fall j 0 hz (rising_mem hE j).1
  obtain ⟨p,_,σ,hσ,hlim⟩ := (h.compact 0 hz).tendsto_subseq hx
  refine ⟨p,?_⟩
  intro t ht
  apply (h.compact t ht).isClosed.mem_of_tendsto hlim
  filter_upwards [(rising_limit E |>.comp hσ.tendsto_atTop).eventually
    (Ioi_mem_nhds ht.2)] with j hj
  exact fall (σ j) t ht (le_of_lt hj)

theorem Defining.exclude_other (h : Defining (Ico 0 E) Y φ) (hc : smallDiameter Y E)
    (hp : ∀ t ∈ Ico 0 E, p ∈ slice φ t) (hne : x ≠ p) :
    ∃ t ∈ Ico 0 E, x ∉ slice φ t := by
  have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε := ‖x-p‖/3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨t,ht,hb⟩ := hc ε he
  have hs (z) (hz : z ∈ slice φ t) : ‖z-Y t 0‖ ≤ ε :=
    h.radius ht he.le (fun u => hb u 0) _ hz
  refine ⟨t,ht,?_⟩
  intro hx
  have hle : ‖x-p‖ ≤ ‖x-Y t 0‖ + ‖Y t 0-p‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (x-Y t 0) (Y t 0-p)
  rw [norm_sub_rev (Y t 0) p] at hle
  have hh := hs x hx
  have hh' := hs p (hp t ht)
  unfold ε at hh hh'
  linarith

theorem terminal_before (φ : Levels) (p : Plane) (ht : t < E) :
    terminal φ p E t = slice φ t := if_neg ht.ne

theorem final_inclusion (ho : Ordered (Ico 0 E) φ)
    (hp : ∀ t ∈ Ico 0 E, p ∈ slice φ t) (hs : s ∈ Icc 0 E)
    (ht : t ∈ Icc 0 E) (hst : s < t) :
    terminal φ p E t ⊆ interior (terminal φ p E s) := by
  have hs' : s ∈ Ico 0 E := ⟨hs.1,hst.trans_le ht.2⟩
  rw [terminal_before _ _ hs'.2]
  rcases ht.2.lt_or_eq with h | h
  · rw [terminal_before _ _ h]
    exact ho _ hs' _ ⟨ht.1,h⟩ hst
  · subst t
    rw [terminal,if_pos rfl]
    let r := (s+E)/2
    have hr : r ∈ Ico 0 E := by unfold r; constructor <;> linarith [hs.1]
    exact singleton_subset_iff.mpr (ho _ hs' _ hr (by unfold r; linarith) (hp r hr))

theorem Defining.final_times (h : Defining (Ico 0 E) Y φ)
    (ho : Ordered (Ico 0 E) φ) (hc : smallDiameter Y E)
    (hp : ∀ t ∈ Ico 0 E, p ∈ slice φ t) (x : Plane) :
    IsClosed {t ∈ Icc 0 E | x ∈ terminal φ p E t} := by
  by_cases he : x = p
  · subst x
    have hh : {t ∈ Icc 0 E | p ∈ terminal φ p E t} = Icc 0 E := by
      ext t
      refine ⟨fun ht => ht.1,fun ht => ⟨ht,?_⟩⟩
      rcases ht.2.lt_or_eq with h' | h'
      · rw [terminal_before _ _ h']
        exact hp t ⟨ht.1,h'⟩
      · simp [terminal,h']
    rw [hh]
    exact isClosed_Icc
  obtain ⟨b,hb,hx⟩ := h.exclude_other hc hp he
  have hh : {t ∈ Icc 0 E | x ∈ terminal φ p E t} =
      Icc 0 b ∩ (fun t => φ t x) ⁻¹' Iic 0 := by
    ext t
    constructor
    · intro ht
      have ht' : t < E := by
        rcases ht.1.2.lt_or_eq with ht' | ht'
        · exact ht'
        · have hs := ht.2
          simp [terminal,ht',he] at hs
      have hu : x ∈ slice φ t := by rw [← terminal_before φ p ht']; exact ht.2
      have hl : t ≤ b := le_of_not_gt (fun hbt =>
        hx (interior_subset (ho b hb t ⟨ht.1.1,ht'⟩ hbt hu)))
      exact ⟨⟨ht.1.1,hl⟩,hu⟩
    · rintro ⟨ht,hx'⟩
      have hu := ht.2.trans_lt hb.2
      exact ⟨⟨ht.1,hu.le⟩,by rw [terminal_before _ _ hu]; exact hx'⟩
  rw [hh]
  have hs : Icc 0 b ⊆ Ico 0 E := fun _ ht => ⟨ht.1,ht.2.trans_lt hb.2⟩
  exact ((h.time x).mono hs).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic

theorem Defining.final_open (h : Defining (Ico 0 E) Y φ)
    (ht : t ∈ Ico 0 E) (hx : x ∈ interior (terminal φ p E t)) :
    ∀ᶠ s in 𝓝 t, s ∈ Icc 0 E → x ∈ terminal φ p E s := by
  rw [terminal_before _ _ ht.2] at hx
  have hu := (h.interior_iff ht).mp hx
  have he : ∀ᶠ s in 𝓝[Ico 0 E] t, φ s x < 0 :=
    (h.time x t ht).eventually (Iio_mem_nhds hu)
  filter_upwards [eventually_nhdsWithin_iff.mp he,Iio_mem_nhds ht.2] with s hs hs'
  intro h₁
  rw [terminal_before _ _ (show s < E from hs')]
  exact (hs ⟨h₁.1,hs'⟩).le

theorem Defining.terminal_domains (h : Defining (Ico 0 E) Y φ)
    (ho : Ordered (Ico 0 E) φ) (hc : smallDiameter Y E) (hE : 0 < E) :
    ∃ p, Nested (terminal φ p E) p E := by
  obtain ⟨p,hp⟩ := h.center_exists ho hE
  exact ⟨p,hE,by simp [terminal],fun _ hs _ ht => final_inclusion ho hp hs ht,
    h.final_times ho hc hp,fun _ _ ht hx => h.final_open ht hx⟩

#print axioms rising_mem
#print axioms rising_limit
#print axioms Defining.center_exists
#print axioms Defining.exclude_other
#print axioms terminal_before
#print axioms final_inclusion
#print axioms Defining.final_times
#print axioms Defining.final_open
#print axioms Defining.terminal_domains

end Helmholtz.Concentration.Shortening.Rounding.Evolution
end
