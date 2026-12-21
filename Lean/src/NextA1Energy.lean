import HourSharedClock

/-! Select a single positive open energy band after enlarging the
profile. Adjoining 1 makes the extrema available even for a zero
test profile. -/
noncomputable section
namespace Helmholtz.Nontrapping.ShellGain.Early

open Set
open Helmholtz.P1S4Profile (Profile)
open Helmholtz.Nontrapping.WindowCommutators.Stone.Sc.TimeGap (Energy)

theorem energy_band {χ : ℝ → ℝ} (H : Profile χ) :
    ∃ (ϑ : ℝ → ℝ) (a b : ℝ), 0 < a ∧ a < b ∧ Energy χ a b ∧ Energy ϑ a b ∧
      ∀ E ∈ tsupport χ, ϑ E = 1 := by
  obtain ⟨ϑ,hϑ,he⟩ := H.enlarge
  let K := tsupport ϑ ∪ ({1} : Set ℝ)
  have hk : IsCompact K := hϑ.compact.union isCompact_singleton
  have h₀ : (1:ℝ) ∈ K := Or.inr rfl
  obtain ⟨x,hx,hl⟩ := hk.exists_isLeast ⟨1,h₀⟩
  obtain ⟨y,_,hu⟩ := hk.exists_isGreatest ⟨1,h₀⟩
  have hx' : 0 < x := by
    rcases hx with hx|hx
    · exact hϑ.positive hx
    · exact (show x = 1 from hx) ▸ zero_lt_one
  have hx₁ : x ≤ 1 := hl h₀
  have hy₁ : 1 ≤ y := hu h₀
  have hab : x/2 < y+1 := by linarith
  have hh : tsupport ϑ ⊆ Ioo ((x/2)^2) ((y+1)^2) := by
    intro E hE
    have h : E ∈ K := Or.inl hE
    exact ⟨lt_of_lt_of_le (by nlinarith) (hl h),lt_of_le_of_lt (hu h) (by nlinarith)⟩
  have hs : tsupport χ ⊆ tsupport ϑ := by
    intro E hE
    exact subset_tsupport ϑ (show ϑ E ≠ 0 by rw [he E hE];exact one_ne_zero)
  exact ⟨ϑ,x/2,y+1,half_pos hx',hab,⟨half_pos hx',hab.le,H,hs.trans hh⟩,
    ⟨half_pos hx',hab.le,hϑ,hh⟩,he⟩

end Helmholtz.Nontrapping.ShellGain.Early
end
