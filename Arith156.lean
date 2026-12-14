import WeightedScheme
import Arith157
namespace Counting.Corr
open Boost
def rho (m k : Nat) : Nat := if 10*k < 3*m then 4 else 5
def norm (a b : Nat) := (a*b)^3 * (a*b)^3
def capped (m k : Nat) := wsq m k (rho m k) 4 * m^9 / norm (rho m k) 4
def penaltyW (m k : Nat) :=
  let A := wins m k .naked
  A * D m + (D m - A) * capped m k
def costW (m : Nat) := S (List.range m) fun i => penaltyW m (i+1)
def minimumW : Nat := (9254 * 512^55) / 25600
def boundW (a b c : Kind) :=
  a.count + b.count + c.count = 3 → minimumW ≤ total 512 a b c
instance (a b c : Kind) : Decidable (boundW a b c) := by unfold boundW; infer_instance
set_option maxRecDepth 12000
set_option maxHeartbeats 30000000
theorem minBoundW (a b c : Kind) : boundW a b c := by
  rcases a with ⟨f,i⟩
  rcases b with ⟨g,j⟩
  rcases c with ⟨h,k⟩
  revert f i g j h k
  decide +kernel
theorem enoughW : 99 * 512^55 * D 512 + 256 * costW 512 <
    256 * ((minimumW + minimumW) * D 512) := by decide +kernel
#print axioms minBoundW
#print axioms enoughW
end Counting.Corr
