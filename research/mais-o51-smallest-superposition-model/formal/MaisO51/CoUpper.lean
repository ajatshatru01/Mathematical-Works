import MaisO51.CoExclude
import MaisO51.CoLocal
import MaisO51.CoCover

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem co_axes {z : Config} (hw : Winner coP z) : Axis z := by
  refine co_exclude ?_ hw
  intro d h k hd hh hk
  exact (CoCoverProof (d:=d) (h:=h) (k:=k) (by simpa using hd)
    (by simpa using hh) (by simpa using hk)).elim id co_local

theorem co_enclosure {c : ℝ} (hc : Cut (3/5) (9/10) c) :
    c ∈ Ioo coLo coHi ∧ c*10/9 ∈ Ioo (coLo*10/9) (coHi*10/9) := by
  have hlo := coLo_lt hc
  have hup : c < coHi := by
    apply lt_of_not_ge
    intro he
    rcases he.eq_or_lt with rfl|hlt
    · obtain ⟨z,hz,hn⟩ := (coexist_pair hc).2.1.2
      exact hn (co_axes hz)
    · obtain ⟨z,hz⟩ := winner_exists co_domain.1
      exact (cut_super co_domain.1.1 hc co_domain.1.2).mpr hlt ⟨z,hz,co_axes hz⟩
  exact ⟨⟨hlo,hup⟩,by constructor <;> linarith⟩

#print axioms co_axes
#print axioms co_enclosure

end
end MaisO51
