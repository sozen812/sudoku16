import SchemeMom
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def weight (k a b : Nat) (x : α) (r : Rank α) := if high k r x then b else a
def gate (k a b : Nat) (x : α) (f : Rank α → Nat) (r : Rank α) :=
  weight k a b x r * bypass k x f r
theorem Mom.gate {l u : List α} {f : Rank α → Nat} {m n : Nat}
    (a : Mom m l u f n) (k v w : Nat) (hk : k ≤ m) (x : α) :
    Mom m l (x::u) (Corr.gate k v w x f) (k*((v*v)*n) + (m-k)*(m^u.length*((w*m^l.length)*(w*m^l.length)))) := by
  constructor
  · intro y r s t i
    simp only [List.mem_cons,not_or] at s
    simp only [Corr.gate,weight,Corr.bypass,high,other _ (Ne.symm s.1),a.stable y r s.2]
    rfl
  intro d r
  rw [List.nodup_append,List.nodup_cons] at d
  have nx : x ∉ l := fun h => d.2.2 x h x List.mem_cons_self rfl
  have nd : (l++u).Nodup := List.nodup_append.mpr
    ⟨d.1,d.2.1.2,fun y hy z hz => d.2.2 _ hy z (List.mem_cons_of_mem _ hz)⟩
  have e (t : Rank α) :
      mass m l (Corr.gate k v w x f) t =
      if high k t x then w*m^l.length else v*mass m l f t := by
    unfold Corr.gate weight Corr.bypass high
    rw [freeze m l x nx (fun i s => (if decide (k ≤ i) then w else v) * (if decide (k ≤ i) then 1 else f s))]
    split <;> simp [massConst,massScale,Nat.mul_comm]
  rw [step,← splitSum m k hk]
  apply cong
  intro i _
  have h : mass m u (sq (mass m l (Corr.gate k v w x f))) (put r x i) =
      mass m u (fun t => if decide (k ≤ i) then (w*m^l.length)*(w*m^l.length)
                          else (v*v)*sq (mass m l f) t) (put r x i) := by
    rw [commutePut m u x d.2.1.1,commutePut m u x d.2.1.1]
    apply congrArg (fun w => mass m u w r)
    funext t
    simp only [sq,e,high,same]
    split <;> ac_rfl
  rw [h]
  by_cases t : i < k
  · simp [t,Nat.not_le.mpr t,massScale,a.size nd]
  · simp [t,Nat.le_of_not_gt t,massConst]


end Counting.Corr
