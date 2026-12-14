import Rev154
import Arith154
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def Chance (m : Nat) (u : List α) (f : Rank α → Bool) (n p : Nat) :=
  ∀ r, n*m^u.length ≤ m^p * mass m u (bit f) r
structure Decreasing (m : Nat) (u : List α) (f : Rank α → Bool) (n p : Nat) : Prop where
  fall : Falling (bit f)
  prob : Chance m u f n p

variable {m n p j q : Nat} {u l : List α} {f g : Rank α → Bool}
theorem Decreasing.mul (pos : 0 < m) (a : Decreasing m u f n p) (b : Decreasing m u g j q) :
    Decreasing m u (fun t => f t && g t) (n*j) (p+q) := by
  constructor
  · intro r s e
    simp only [bit,andMul]
    exact Nat.mul_le_mul (a.fall r s e) (b.fall r s e)
  intro r
  have t := revHarris m u a.fall b.fall r
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n := u.length) pos)
  rw [Nat.pow_add,show bit (fun t => f t && g t) = fun t => bit f t * bit g t from
    funext (fun t => andMul _ _)]
  calc
    _ = n*m^u.length * (j*m^u.length) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul (a.prob r) (b.prob r)
    _ = m^p*m^q * (mass m u (bit f) r * mass m u (bit g) r) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ t
    _ = _ := by ac_rfl

theorem fromSmall (sub : l ⊆ u) (lo : ∀ r, n ≤ mass m l (bit f) r) :
    Chance m u f n l.length := by
  intro r
  have e := massMono m u (f := fun _ => n) (g := mass m l (bit f)) r lo
  rw [massConst,resampleMany m u l sub,Nat.mul_comm] at e
  exact e

theorem against (sub : l ⊆ u) (up : Up f) (hi : ∀ r, mass m l (bit f) r ≤ n) :
    Decreasing m u (fun t => !(f t)) (m^l.length-n) l.length := by
  constructor
  · intro r s e
    have h := up r s e
    unfold bit
    cases p : f r <;> cases q : f s <;> simp_all
  apply fromSmall sub
  intro r
  have e : mass m l (bit f) r + mass m l (bit (fun t => !(f t))) r = m^l.length := by
    rw [← massPlus,show (fun t => bit f t + bit (fun s => !(f s)) t) = fun _ => 1 by
      funext t; simp only [bit]; cases f t <;> rfl,massConst,Nat.mul_one]
  have := hi r
  omega

theorem independentHigh (sub : l ⊆ u) (size : ∀ r, mass m l (bit f) r = j)
    (inv : Fixed l (bit g)) (b : Chance m u g n p) :
    Chance m u (fun t => f t && g t) (j*n) (l.length+p) := by
  have e : mass m l (bit (fun t => f t && g t)) = fun r => j * bit g r := by
    funext r
    rw [show bit (fun t => f t && g t) = fun t => bit g t * bit f t by
      funext t; simp only [bit,andMul,Nat.mul_comm],factor m l _ _ r inv,size,Nat.mul_comm]
  intro r
  rw [Nat.pow_add,Nat.mul_comm (m^l.length),Nat.mul_assoc (m^p),← resampleMany m u l sub,e,massScale]
  calc
    _ = j*(n*m^u.length) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left j (b r)
    _ = _ := by ac_rfl
end Counting.Corr
