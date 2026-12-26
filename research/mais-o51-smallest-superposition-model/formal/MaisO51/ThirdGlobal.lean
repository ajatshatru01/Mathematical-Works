import MaisO51.ThirdConditional
import MaisO51.ThirdCover

namespace MaisO51
noncomputable section
open Set

theorem third_count : (winners thirdP).ncard = 4 ∧ (strongReps thirdP).ncard = 1 := by
  apply third_count_of_cover
  intro d h k hd hh hk
  exact ThirdCoverProof (d:=d) (h:=h) (k:=k) (by simpa using hd) (by simpa using hh) (by simpa using hk)

#print axioms third_count

end
end MaisO51
