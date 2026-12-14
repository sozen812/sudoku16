import Score163
import Restore
namespace Counting.Boost
variable {α : Type}
theorem scoreLe (m : Nat) (gs : Scheme α) (x : α) (a : Rank α) :
    score m gs x a ≤ 1 := by
  unfold score
  split
  · exact Bool.toNat_le _
  · decide

theorem restore (m : Nat) (gs : α → Scheme α) (a : Rank α)
    (P : α → Prop) (given : ∀ x, score m (gs x) x a = 0 → P x)
    (deduce : ∀ x, ((gs x).ok .naked (a x+1) a = true ∨
      (gs x).ok .hidden (a x+1) a = true) → (∀ y, a x < a y → P y) → P x)
    (x : α) : P x := by
  by_cases e : score m (gs x) x a = 0
  · exact given x e
  have lt : a x < m := by
    apply Nat.lt_of_not_ge
    intro h
    exact e (by simp [score,Nat.not_lt.mpr h])
  have orTest : ((gs x).ok .naked (a x+1) a || (gs x).ok .hidden (a x+1) a) = true := by
    unfold score either at e
    rw [ite_eq_left lt] at e
    cases h : ((gs x).ok .naked (a x+1) a || (gs x).ok .hidden (a x+1) a)
    · rw [h] at e; exact False.elim (e rfl)
    · rfl
  apply deduce x (Bool.or_eq_true _ _ |>.mp orTest)
  intro y hy
  exact restore m gs a P given deduce y
termination_by m - a x
decreasing_by omega

theorem defining [DecidableEq α] {β : Type} (l : List α) (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs : α → Scheme α)
    (ready : ∀ x, Ready (gs x) x)
    (G : α → β) (legal : (α → β) → Prop)
    (deduce : ∀ K, legal K → ∀ a : Rank α, ∀ x,
      ((gs x).ok .naked (a x+1) a = true ∨ (gs x).ok .hidden (a x+1) a = true) →
      (∀ y, a x < a y → K y = G y) → K x = G x) :
    ∃ H : List α, H.length ≤ 163 ∧ ∀ K, legal K → (∀ x ∈ H, K x = G x) → K = G := by
  obtain ⟨a,ha⟩ := many len all gs ready
  refine ⟨l.filter (fun x => score 256 (gs x) x a == 0),?_,?_⟩
  · have := tally l (fun x => score 256 (gs x) x a) (fun x => scoreLe ..)
    omega
  · intro K hk agree
    funext x
    exact restore 256 gs a (fun y => K y = G y)
      (fun y e => agree y (List.mem_filter.mpr ⟨all y,beq_iff_eq.mpr e⟩)) (deduce K hk a) x

#print axioms defining
end Counting.Boost
