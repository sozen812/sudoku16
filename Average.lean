import Mass
namespace Counting
variable {α : Type} [DecidableEq α]

theorem globalBound (m : Nat) (positive : 0 < m)
    (l : List α) (len : l.length = 256) (cells : α → List α)
    (score : Rank α → α → Nat) (total : Nat)
    (arith : 82*m^55 < 256*total)
    (inside : ∀ x ∈ l, cells x ⊆ l)
    (width : ∀ x ∈ l, (cells x).length = 55)
    (localCount : ∀ x ∈ l, ∀ r, total ≤ mass m (cells x) (fun a => score a x) r) :
    ∃ a, 82 < S l (score a) := by
  let r : Rank α := fun _ => 0
  apply average m l r
  have bound (x : α) (hx : x ∈ l) :
      m^l.length * total ≤ m^55 * mass m l (fun a => score a x) r := by
    have e := massMono m l (f := fun _ => total)
      (g := mass m (cells x) (fun a => score a x)) r (localCount x hx)
    rw [massConst,resampleMany m l _ (inside x hx),width x hx] at e
    exact e
  have s := mono l (f := fun _ => m^l.length * total)
    (g := fun x => m^55 * mass m l (fun a => score a x) r) bound
  rw [constant,scale] at s
  rw [massSum]
  have a := Nat.mul_lt_mul_of_pos_left arith (Nat.pow_pos positive (n := l.length))
  apply Nat.lt_of_mul_lt_mul_left (a := m^55)
  calc
    _ = m^l.length * (82*m^55) := by ac_rfl
    _ < m^l.length * (256*total) := a
    _ = l.length * (m^l.length * total) := by rw [len]; ac_rfl
    _ ≤ _ := s
#print axioms globalBound
end Counting
