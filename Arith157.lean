import SchemeMom
namespace Counting.Corr
open Boost
def D (m : Nat) := m^54
def penalty (m k : Nat) :=
  let A := wins m k .naked
  A * D m + (D m - A) * (schemeSq m k * m^9)
def cost (m : Nat) := S (List.range m) fun i => penalty m (i+1)
def minimum : Nat := (9228 * 256^55) / 25600
def bound (a b c : Kind) :=
  a.count + b.count + c.count = 3 → minimum ≤ total 256 a b c
instance (a b c : Kind) : Decidable (bound a b c) := by unfold bound; infer_instance
set_option maxRecDepth 6000
set_option maxHeartbeats 30000000
theorem minBound (a b c : Kind) : bound a b c := by
  rcases a with ⟨f,i⟩
  rcases b with ⟨g,j⟩
  rcases c with ⟨h,k⟩
  revert f i g j h k
  decide +kernel
theorem enough : 98 * 256^55 * D 256 + 256 * cost 256 <
    256 * ((minimum + minimum) * D 256) := by decide +kernel
#print axioms minBound
#print axioms enough
end Counting.Corr
