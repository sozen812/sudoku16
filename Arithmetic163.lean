import Boost
namespace Counting.Boost
set_option maxRecDepth 6000 in
set_option maxHeartbeats 30000000 in
theorem enough163 (a b c : Kind) : arithmetic a b c := by
  rcases a with ⟨f,i⟩
  rcases b with ⟨g,j⟩
  rcases c with ⟨h,k⟩
  revert f i g j h k
  decide +kernel
#print axioms enough163
end Counting.Boost
