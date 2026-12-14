import Arith156
namespace Counting.Corr
open Boost
def wa (m k : Nat) := 2*m*m + 3*k*k
def wb (m : Nat) := 2*m*m
def twin (m k a b : Nat) (big : Bool) :=
  headWays m k .both true big * (m*(b*b)) +
  headWays m k .both false big * ((m-k)*(a*a))
def twinPart (m k a b : Nat) (x : Kind) :=
  let s := x.small.val
  let l := 3-s
  headWays m k .both true x.big * (m*(b*b)) *
    (tailWays m k .both true s l * m^3) +
  headWays m k .both false x.big * ((m-k)*(a*a)) *
    (twin m k 1 1 false ^ s * twin m k 1 1 true ^ l)
def twinWays (m k a b : Nat) (x y z : Kind) :=
  twin m k b a false ^ 3 * (twinPart m k a b x *
    (twinPart m k a b y * twinPart m k a b z))
def gain155 (m k : Nat) (x y z : Kind) :=
  2 * union m k x y z * D m +
  twinWays m k (wa m k) (wb m) x y z * m^39 / norm (wa m k) (wb m)
def loss155 (m k : Nat) :=
  wins m k .naked * D m +
  (wsq m k (wa m k) (wb m) * m^63 + norm (wa m k) (wb m) - 1) / norm (wa m k) (wb m)
def threshold155 : Nat := 23433 * 512^109 / 25600
def bound155 (a b c : Kind) := a.count + b.count + c.count = 3 →
  threshold155 ≤ S (List.range 512) (fun i => gain155 512 (i+1) a b c)
instance (a b c : Kind) : Decidable (bound155 a b c) := by unfold bound155; infer_instance
set_option maxRecDepth 15000
set_option maxHeartbeats 60000000
theorem lossBound155 : 100 * 512^109 + 256 * S (List.range 512) (fun i => loss155 512 (i+1)) <
    256 * threshold155 := by decide +kernel
theorem gainBound155 (a b c : Kind) : bound155 a b c := by
  rcases a with ⟨f,i⟩
  rcases b with ⟨g,j⟩
  rcases c with ⟨h,k⟩
  revert f i g j h k
  decide +kernel
#print axioms gainBound155
end Counting.Corr
