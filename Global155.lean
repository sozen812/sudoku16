import Cross155
namespace Counting.Corr
variable {α : Type} [DecidableEq α]
theorem sameFixed (m : Nat) (l : List α) (f : Rank α → Nat) : Fixed l (mass m l f) := by
  intro x hx
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    intro r i
    rw [step,step]
    apply cong
    intro j _
    rcases List.mem_cons.mp hx with h|h
    · subst y; rw [twice]
    · by_cases e : x = y
      · subst y; rw [twice]
      · rw [swap _ e,ih h]
theorem stableBoth (m : Nat) {l k : List α} {f : Rank α → Nat}
    (h : Fixed k f) (dis : ∀ x ∈ l, x ∉ k) :
    Fixed (l++k) (mass m l f) := by
  intro x hx
  rcases List.mem_append.mp hx with p|p
  · exact sameFixed m l f x p
  · exact fixedMass m h (fun y hy t => dis y t hy) x p

def bias (m : Nat) (l : List α) (f d : Rank α → Nat) (r : Rank α) :=
  mass m l f r * (f r * d r)

theorem globalCross (m : Nat) (pos : 0 < m) {l k u : List α} {a d f g w v : Rank α → Nat}
    (ha : Inc a) (hf : Inc f) (hg : Inc g) (hd : ∀ t, a t + d t = 1)
    (fw : Fixed k (fun t => w t * f t)) (gv : Fixed l (fun t => v t * g t))
    (hw : Fixed l w) (hv : Fixed k v)
    (dis : ∀ x ∈ l, x ∉ k) (eq : l.length = k.length) (sub : l++k ⊆ u) (r : Rank α) :
    2*(m^l.length * mass m u (fun t => d t * ((w t * f t) * (v t * g t))) r) ≤
    mass m u (bias m l (fun t => w t * f t) d) r +
    mass m u (bias m k (fun t => v t * g t) d) r := by
  have gv' : Fixed (l++k) (mass m k (fun t => v t * g t)) := by
    intro x hx
    apply stableBoth m gv (fun y hy t => dis y t hy) x
    simpa only [List.mem_append,or_comm] using hx
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n := (l++k).length) pos)
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ (m^l.length),Nat.mul_add,
      ← resampleMany m u _ sub,← resampleMany m u _ sub,← resampleMany m u _ sub,
      ← massScale,← massScale,← massPlus]
  apply massMono
  intro t
  unfold bias
  rw [factor m _ _ _ t (stableBoth m fw dis),factor m _ _ _ t gv']
  exact localCross m ha hf hg hd fw gv hw hv dis eq t
end Counting.Corr
