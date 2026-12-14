import ProductCount
namespace Counting.Boost
def localPass (mode : Mode) (flag r c b z : Bool) : Bool :=
  (z == flag) && pass mode r c b z
def headShort (m k : Nat) (mode : Mode) (flag : Bool) :=
  branch m k fun r => branch m k fun c => branch m k fun z =>
    (localPass mode flag r c false z).toNat
def headLong (m k : Nat) (mode : Mode) (flag : Bool) :=
  branch m k fun r => branch m k fun c => branch m k fun b => branch m k fun z =>
    (localPass mode flag r c b z).toNat
def headWays (m k : Nat) (mode : Mode) (flag isLong : Bool) :=
  if isLong then headLong m k mode flag else headShort m k mode flag
def prod (m k : Nat) (mode : Mode) (s l : Nat) :=
  short m k mode ^ s * long m k mode ^ l
def tailWays (m k : Nat) (mode : Mode) (flag : Bool) (s l : Nat) :=
  if flag then match mode with
    | .hidden => m^(3*s+4*l)
    | _ => prod m k .naked s l
  else prod m k mode s l
def part (m k : Nat) (mode : Mode) (isLong : Bool) (s l : Nat) :=
  headWays m k mode true isLong * tailWays m k mode true s l +
  headWays m k mode false isLong * tailWays m k mode false s l
structure Kind where
  big : Bool
  small : Fin 4

def Kind.count (a : Kind) := (!a.big).toNat + a.small.val

def portion (m k : Nat) (mode : Mode) (a : Kind) :=
  part m k mode a.big a.small.val (3-a.small.val)
def ways (m k : Nat) (a b c : Kind) (mode : Mode) :=
  short m k mode ^ 3 * (portion m k mode a *
    (portion m k mode b * portion m k mode c))
def union (m k : Nat) (a b c : Kind) :=
  ways m k a b c .naked + ways m k a b c .hidden - ways m k a b c .both
def total (m : Nat) (a b c : Kind) :=
  S (List.range m) fun i => union m (i+1) a b c
def arithmetic (a b c : Kind) := a.count + b.count + c.count = 3 →
  92 * 256^55 < 256 * total 256 a b c
instance (a b c : Kind) : Decidable (arithmetic a b c) := by unfold arithmetic; infer_instance

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem sample : arithmetic ⟨false,0⟩ ⟨false,0⟩ ⟨false,0⟩ := by decide +kernel
end Counting.Boost
