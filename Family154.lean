import Pattern154
import Step155
namespace Counting.Corr
variable {α ι : Type} [DecidableEq α]
theorem disjointSum (l : List ι) (f : ι → Bool)
    (dis : l.Pairwise (fun i j => f i → f j → False)) :
    S l (fun i => (f i).toNat) ≤ 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp dis
    rw [cons]
    cases e : f i
    · simpa using ih b
    have z := Counting.cong l (f := fun j => (f j).toNat) (g := fun _ => 0)
      (fun j hj => by cases h : f j; rfl; exact False.elim (a j hj e h))
    simp [z,constant]

theorem extraMass (m k : Nat) (pos : 0 < m) (hk : k ≤ m)
    {u : List α} (len : u.length = 54) (l : List ι)
    (p : ι → Pattern α) (e : ι → Nat)
    (valid : ∀ i ∈ l, (p i).Valid u (e i))
    (dis : l.Pairwise (fun i j => ∀ r, (p i).ok k r → (p j).ok k r → False))
    (count : bonus154 m k = S l (fun i => floor154 m k (e i)))
    (f g : Rank α → Nat) (main : ∀ r, f r ≤ g r)
    (more : ∀ i ∈ l, ∀ r, (p i).ok k r → f r + 1 ≤ g r) (r : Rank α) :
    mass m u f r + bonus154 m k ≤ mass m u g r := by
  rw [count]
  have a := mono l (f := fun i => floor154 m k (e i))
    (g := fun i => mass m u (bit ((p i).ok k)) r)
    (fun i hi => Pattern.floor m k pos hk (valid i hi) len r)
  apply Nat.le_trans (Nat.add_le_add_left a _)
  unfold bit
  rw [← massSum m u l (fun t i => ((p i).ok k t).toNat),← massPlus]
  apply massMono
  intro t
  by_cases yes : ∃ i ∈ l, (p i).ok k t = true
  · obtain ⟨i,hi,h⟩ := yes
    have d := disjointSum l (fun j => (p j).ok k t) (dis.imp (fun v => v t))
    exact Nat.le_trans (Nat.add_le_add_left d _) (more i hi t h)
  have z := Counting.cong l (f := fun j => ((p j).ok k t).toNat) (g := fun _ => 0)
    (fun j hj => by cases h : (p j).ok k t; rfl; exact False.elim (yes ⟨j,hj,h⟩))
  simp [z,constant,main t]
end Counting.Corr
