import MaisO51.ThirdTensor

namespace MaisO51
noncomputable section
open Set

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem thirdEdgeSample : boxCheck thirdTensor (boxMatrix 126 127 128) (boxMatrix 122 123 256) (boxMatrix 122 123 256) = true := by
  decide +kernel

#print axioms thirdEdgeSample

end
end MaisO51
