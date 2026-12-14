import ProductCount
namespace Counting.Corr
theorem rightScale {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    S l (fun x => f x * c) = S l f * c := by
  simp only [Nat.mul_comm _ c,scale]

theorem align (a b c d : Nat) (h : a ≤ b) (g : c ≤ d) :
    a*d + b*c ≤ a*c + b*d := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le g
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem cheb (l : List Nat) (f g : Nat → Nat)
    (hf : ∀ i j, i ≤ j → f i ≤ f j) (hg : ∀ i j, i ≤ j → g i ≤ g j) :
    S l f * S l g ≤ l.length * S l (fun i => f i * g i) := by
  have h (i j) : f i * g j + f j * g i ≤ f i * g i + f j * g j := by
    rcases Nat.le_total i j with e|e
    · exact align _ _ _ _ (hf i j e) (hg i j e)
    · rw [Nat.add_comm,Nat.add_comm (f i * g i)]
      exact align _ _ _ _ (hf j i e) (hg j i e)
  have e := mono l (f := fun i => S l (fun j => f i*g j + f j*g i))
    (g := fun i => S l (fun j => f i*g i + f j*g j))
    (fun i _ => mono _ (fun j _ => h i j))
  simp only [plus,constant,scale,rightScale] at e
  have d : S l (fun x => f x * (l.length * g x)) = l.length * S l (fun x => f x * g x) := by
    rw [← scale]; apply cong; intro i _; ac_rfl
  omega

variable {α : Type} [DecidableEq α]
def Inc (f : Rank α → Nat) := ∀ r s, (∀ x, r x ≤ s x) → f r ≤ f s
theorem massInc (m : Nat) (l : List α) {f : Rank α → Nat} (hf : Inc f) :
    Inc (mass m l f) := by
  induction l with
  | nil => exact hf
  | cons x l ih =>
    intro r s h
    rw [step,step]
    apply mono
    intro i _
    apply ih
    intro y
    unfold put
    split
    · exact Nat.le_refl _
    exact h y

theorem harris (m : Nat) (l : List α) {f g : Rank α → Nat} (hf : Inc f) (hg : Inc g)
    (r : Rank α) : mass m l f r * mass m l g r ≤ m^l.length * mass m l (fun a => f a * g a) r := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih =>
    rw [step,step,step,List.length_cons,Nat.pow_succ,Nat.mul_comm (m^l.length),Nat.mul_assoc]
    have lift (w : Rank α → Nat) (h : Inc w) (i j : Nat) (e : i ≤ j) :
        mass m l w (put r x i) ≤ mass m l w (put r x j) := by
      apply massInc m l h
      intro y
      unfold put
      split <;> omega
    have c := cheb (List.range m) (fun i => mass m l f (put r x i))
      (fun i => mass m l g (put r x i)) (lift _ hf) (lift _ hg)
    rw [List.length_range] at c
    apply Nat.le_trans c
    apply Nat.mul_le_mul_left
    rw [← scale]
    exact mono _ (fun i _ => ih (put r x i))
#print axioms harris
end Counting.Corr
