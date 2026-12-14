import Arith155
namespace Counting.Corr
def missed154 (m k : Nat) := m^7 - (m-k)*(m^2-k^2)^3
def nakedMiss154 (m k n : Nat) := m^(3*n) - (m^3-k^3)^n
def block154 (m k e : Nat) :=
  (m-k)^(6+e) * (k^(1+e) * (nakedMiss154 m k (14-2*e) * (missed154 m k * missed154 m k)))
def bonus154 (m k : Nat) := 9*(block154 m k 1 / m^5) + 18*(block154 m k 2 / m)
def allBonus154 (m : Nat) := S (List.range m) fun i => bonus154 m (i+1)
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
theorem enough154 : 101*512^109 + 256*S (List.range 512) (fun i => loss155 512 (i+1)) <
    256*(threshold155 + allBonus154 512 * D 512) := by decide +kernel
#print axioms enough154
end Counting.Corr
