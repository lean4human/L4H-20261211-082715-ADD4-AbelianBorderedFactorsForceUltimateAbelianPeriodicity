import Target
import HeightWord

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨s,p,hp,hc⟩ := h 2 (by decide) Border.w ⟨100, Border.border⟩
  exact Border.noPeriod s p hp hc
