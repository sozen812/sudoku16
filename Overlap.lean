import Harris
namespace Counting.Corr
variable {α : Type} [DecidableEq α]
def Fixed (l : List α) (f : Rank α → Nat) :=
  ∀ x ∈ l, ∀ r i, f (put r x i) = f r

theorem commutePut (m : Nat) (l : List α) (x : α) (nx : x ∉ l) (i : Nat)
    (g : Rank α → Nat) (r : Rank α) :
    mass m l g (put r x i) = mass m l (fun t => g (put t x i)) r := by
  induction l generalizing r with
  | nil => rfl
  | cons y l ih =>
    simp at nx
    rw [step,step]
    apply cong
    intro j _
    rw [swap _ nx.1,ih nx.2]

theorem fixedMass (m : Nat) {l k : List α} {f : Rank α → Nat}
    (h : Fixed l f) (dis : ∀ x ∈ l, x ∉ k) : Fixed l (mass m k f) := by
  intro x hx r i
  rw [commutePut m _ _ (dis x hx),show (fun t => f (put t x i)) = f from funext (fun t => h x hx t i)]

theorem separate (m : Nat) {l k : List α} {f g : Rank α → Nat}
    (hf : Fixed k f) (hg : Fixed l g) (dis : ∀ x ∈ l, x ∉ k) (r : Rank α) :
    mass m (l++k) (fun t => f t * g t) r = mass m l f r * mass m k g r := by
  have e : mass m k (fun t => f t * g t) = fun a => mass m k g a * f a := by
    funext a
    rw [factor m k f g a hf,Nat.mul_comm]
  rw [massAppend,e,factor m l _ _ r (fixedMass m hg dis),Nat.mul_comm]

theorem squares (x y : Nat) : 2 * (x*y) ≤ x*x + y*y := by
  rw [Nat.two_mul,Nat.mul_comm x y,Nat.mul_comm y x]
  rcases Nat.le_total x y with h|h
  · simpa only [Nat.mul_comm y x] using align x y x y h h
  · rw [Nat.add_comm (x*x)]
    simpa only [Nat.mul_comm y x] using align y x y x h h

theorem overlap (m : Nat) {l k u : List α} {f g : Rank α → Nat}
    (hf : Fixed k f) (hg : Fixed l g) (dis : ∀ x ∈ l, x ∉ k) (sub : l++k ⊆ u) (r : Rank α) :
    2 * (m^(l++k).length * mass m u (fun t => f t * g t) r) ≤
    mass m u (fun t => mass m l f t * mass m l f t) r +
    mass m u (fun t => mass m k g t * mass m k g t) r := by
  rw [← resampleMany m u _ sub,← massScale,← massPlus]
  apply massMono
  intro t
  rw [separate m hf hg dis]
  exact squares _ _
end Counting.Corr
#print axioms Counting.Corr.overlap
