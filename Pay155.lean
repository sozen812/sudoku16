import Match155
namespace Counting.Corr
theorem roundup (a n : Nat) (p : 0 < n) : a ≤ ((a+n-1)/n)*n := by
  have q := Nat.mod_lt (a+n-1) p
  have e := Nat.mod_add_div (a+n-1) n
  rw [Nat.mul_comm n] at e
  omega

theorem pay155 (x y z a b c u w m n : Nat) (hn : 0 < n)
    (e : x+y=z+a+b)
    (q : 2*(m^15*(n*b))+c+u ≤ 2*(m^24*w)) :
    (2*x*D m + c*m^39/n) + (2*y*D m + u*m^39/n) ≤
      2*(z*D m+(a*D m+(w*m^63+n-1)/n)) := by
  have q' : 2*(b*D m)*n + c*m^39 + u*m^39 ≤ 2*(w*m^63) := by
    have r := Nat.mul_le_mul_right (m^39) q
    rw [Nat.add_mul,Nat.add_mul] at r
    unfold D
    rw [show m^54 = m^15*m^39 from Nat.pow_add m 15 39,show m^63 = m^24*m^39 from Nat.pow_add m 24 39]
    calc
      _ = 2*(m^15*(n*b))*m^39 + c*m^39 + u*m^39 := by ac_rfl
      _ ≤ _ := r
      _ = _ := by ac_rfl
  have l := Nat.div_mul_le_self (c*m^39) n
  have r := Nat.div_mul_le_self (u*m^39) n
  have s := roundup (w*m^63) n hn
  have h : 2*(b*D m) + c*m^39/n + u*m^39/n ≤ 2*((w*m^63+n-1)/n) := by
    apply Nat.le_of_mul_le_mul_right _ hn
    rw [Nat.add_mul,Nat.add_mul, Nat.mul_assoc 2 ((w*m^63+n-1)/n)]
    omega
  have E := congrArg (fun t => t*D m) e
  simp only [Nat.add_mul] at E
  rw [Nat.mul_assoc 2 x,Nat.mul_assoc 2 y]
  omega
end Counting.Corr
