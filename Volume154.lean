import Literals154
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
theorem clauseBound (m k a : Nat) (hk : k ≤ m) (h : a ≤ 3) :
    (m^a-k^a)*m^3 ≤ (m^3-k^3)*m^a := by
  have q : k^3*m^a ≤ k^a*m^3 := by
    obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le h
    rw [e,Nat.pow_add,Nat.pow_add]
    calc
      _ ≤ k^a*m^d*m^a := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk _))
      _ = _ := by ac_rfl
  rw [Nat.sub_mul,Nat.sub_mul,Nat.mul_comm (m^a)]
  exact Nat.sub_le_sub_left q _
omit [DecidableEq α] in
theorem smallVolume (m k : Nat) (hk : k ≤ m) (ls : List (List α))
    (small : ∀ l ∈ ls, l.length ≤ 3) :
    volume m k ls * m^(3*ls.length) ≤ (m^3-k^3)^ls.length * m^ls.flatten.length := by
  induction ls with
  | nil => simp [volume]
  | cons l ls ih =>
    have q := Nat.mul_le_mul (clauseBound m k _ hk (small l List.mem_cons_self))
      (ih fun t ht => small t (List.mem_cons_of_mem _ ht))
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.pow_succ (m^3-k^3) ls.length,List.flatten_cons,
      List.length_append,Nat.pow_add]
    simp only [volume,List.map_cons,List.prod_cons] at *
    exact (by
      calc
        _ = ((m^l.length-k^l.length)*m^3) * (volume m k ls * m^(3*ls.length)) := by unfold volume; ac_rfl
        _ ≤ _ := q
        _ = _ := by ac_rfl)

theorem missBound (m k n p : Nat) (pos : 0 < m) (hk : k ≤ m) (u : List α) (ls : List (List α))
    (sub : ls.flatten ⊆ u) (nd : ls.flatten.Nodup)
    (e : volume m k ls * m^p ≤ n * m^ls.flatten.length) :
    Decreasing m u (fun t => !(allHit k ls t)) (m^p-n) p := by
  have h := hitProduct m k hk ls
  constructor
  · exact (against sub (upHit k ls) (fun r => Nat.le_of_eq (h.size nd r))).fall
  intro r
  have q : m^ls.flatten.length * mass m u (bit (allHit k ls)) r = m^u.length * volume m k ls := by
    rw [← resampleMany m u _ sub, show mass m ls.flatten (bit (allHit k ls)) =
      fun _ => volume m k ls from funext (h.size nd),massConst]
  have w : mass m u (bit (allHit k ls)) r + mass m u (bit (fun t => !(allHit k ls t))) r = m^u.length := by
    rw [← massPlus,show (fun t => bit (allHit k ls) t + bit (fun s => !(allHit k ls s)) t) =
      fun _ => 1 by funext t; simp only [bit]; cases allHit k ls t <;> rfl,massConst,Nat.mul_one]
  · have t : m^p * mass m u (bit (allHit k ls)) r ≤ n*m^u.length := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := ls.flatten.length) pos)
      rw [Nat.mul_left_comm _ (m^p),q]
      calc
        _ = volume m k ls * m^p * m^u.length := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ e
        _ = _ := by ac_rfl
    have y := congrArg (fun z => m^p*z) w
    simp only [Nat.mul_add] at y
    rw [Nat.sub_mul]
    omega
end Counting.Corr
