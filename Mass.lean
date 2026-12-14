import Std
namespace Counting
variable {α β : Type}
def S (l : List α) (f : α → Nat) : Nat := (l.map f).sum
@[simp] theorem nil (f : α → Nat) : S [] f = 0 := rfl
@[simp] theorem cons (a : α) (l : List α) (f : α → Nat) : S (a::l) f = f a + S l f := by simp [S]
theorem cong (l : List α) {f g : α → Nat} (h : ∀ a ∈ l, f a = g a) : S l f = S l g :=
  congrArg List.sum (List.map_congr_left h)
theorem plus (l : List α) (f g : α → Nat) :
    S l (fun x => f x + g x) = S l f + S l g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [cons,ih]; omega
theorem scale (l : List α) (c : Nat) (f : α → Nat) :
    S l (fun x => c * f x) = c * S l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [cons,ih,Nat.mul_add]
theorem constant (l : List α) (c : Nat) : S l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.add_mul,Nat.add_comm]
theorem commute (l : List α) (k : List β) (f : α → β → Nat) :
    S l (fun x => S k (f x)) = S k (fun y => S l (fun x => f x y)) := by
  induction l with
  | nil => simp [constant]
  | cons a l ih => simp only [cons,ih,plus]
theorem mono (l : List α) {f g : α → Nat} (h : ∀ a ∈ l, f a ≤ g a) : S l f ≤ S l g := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [cons,cons]
    exact Nat.add_le_add (h _ (by simp)) (ih (fun x hx => h x (by simp [hx])))

variable [DecidableEq α]
abbrev Rank (α : Type) := α → Nat
def put (r : Rank α) (x : α) (v : Nat) : Rank α := fun y => if y=x then v else r y
@[simp] theorem same (r : Rank α) (x : α) (v : Nat) : put r x v x = v := by simp [put]
@[simp] theorem other (r : Rank α) {x y : α} (ne : y ≠ x) (v : Nat) :
    put r x v y = r y := by simp [put,ne]
theorem twice (r : Rank α) (x : α) (v w : Nat) : put (put r x v) x w = put r x w := by
  funext y; unfold put; grind
theorem swap (r : Rank α) {x y : α} (ne : x ≠ y) (v w : Nat) :
    put (put r x v) y w = put (put r y w) x v := by
  funext a
  unfold put
  grind

def roll (m : Nat) (x : α) (f : Rank α → Nat) (r : Rank α) :=
  S (List.range m) fun i => f (put r x i)
def mass (m : Nat) (l : List α) (f : Rank α → Nat) : Rank α → Nat :=
  l.foldr (roll m) f

variable (m : Nat)
@[simp] theorem zeroMass (f : Rank α → Nat) (r : Rank α) : mass m [] f r = f r := rfl
theorem step (x : α) (l : List α) (f : Rank α → Nat) (r : Rank α) :
    mass m (x::l) f r = S (List.range m) fun i => mass m l f (put r x i) := rfl
theorem massScale (l : List α) (c : Nat) (f : Rank α → Nat) (r : Rank α) :
    mass m l (fun a => c * f a) r = c * mass m l f r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih => simp only [step,ih,scale]
theorem massPlus (l : List α) (f g : Rank α → Nat) (r : Rank α) :
    mass m l (fun a => f a + g a) r = mass m l f r + mass m l g r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih => simp only [step,ih,plus]
theorem massConst (l : List α) (c : Nat) (r : Rank α) :
    mass m l (fun _ => c) r = m^l.length * c := by
  induction l generalizing r with
  | nil => simp
  | cons x l ih => simp only [step,ih,constant,List.length_range,List.length_cons,Nat.pow_succ]; ac_rfl
theorem massSum (l : List α) (k : List β) (f : Rank α → β → Nat) (r : Rank α) :
    mass m l (fun a => S k (f a)) r = S k (fun b => mass m l (fun a => f a b) r) := by
  induction k with
  | nil => simp [massConst]
  | cons b k ih => simp only [cons,massPlus,ih]
theorem massMono (l : List α) {f g : Rank α → Nat} (r : Rank α) (h : ∀ a, f a ≤ g a) :
    mass m l f r ≤ mass m l g r := by
  induction l generalizing r with
  | nil => exact h _
  | cons x l ih => rw [step,step]; exact mono _ (fun _ _ => ih _)

theorem rolls (x y : α) (f : Rank α → Nat) :
    roll m x (roll m y f) = roll m y (roll m x f) := by
  by_cases h : x = y
  · subst y; rfl
  funext r
  unfold roll
  rw [commute]
  exact cong _ fun w _ => cong _ fun v _ => congrArg f (swap r h v w)

theorem push (l : List α) (x : α) (f : Rank α → Nat) :
    mass m l (roll m x f) = roll m x (mass m l f) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    change roll m y (mass m l (roll m x f)) = roll m x (roll m y (mass m l f))
    rw [ih,rolls]

theorem resample (l : List α) {x : α} (hx : x ∈ l) (f : Rank α → Nat) (r : Rank α) :
    mass m l (roll m x f) r = m * mass m l f r := by
  induction l generalizing r with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with e|e
    · subst y
      rw [step,push,step]
      simp only [roll,twice,constant,List.length_range]
    · simp only [step,ih e,scale]

/-- Pointwise lower bounds after resampling a subset give a global bound. -/
theorem resampleMany (l k : List α) (h : k ⊆ l) (f : Rank α → Nat) (r : Rank α) :
    mass m l (mass m k f) r = m^k.length * mass m l f r := by
  induction k with
  | nil => simp [mass]
  | cons x k ih =>
    change mass m l (roll m x (mass m k f)) r = _
    rw [resample m l (h (List.mem_cons_self ..)),ih (fun {_} e => h (List.mem_cons_of_mem _ e)),
      List.length_cons,Nat.pow_succ]
    ac_rfl

theorem average (l : List α) (r : Rank α) (f : Rank α → Nat) (n : Nat)
    (h : m^l.length * n < mass m l f r) : ∃ a, n < f a := by
  apply Classical.byContradiction
  intro no
  have le := massMono m l (f := f) (g := fun _ => n) r
    (fun a => Nat.le_of_not_gt fun e => no ⟨a,e⟩)
  rw [massConst] at le
  exact Nat.not_le.mpr h le

#print axioms resampleMany
#print axioms average
end Counting
