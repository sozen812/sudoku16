import Score154
import Restore
namespace Counting.Corr
open Boost
variable {α : Type}
theorem restore154 (sc : α → Rank α → Nat) (a : Rank α)
    (P : α → Prop) (given : ∀ x, sc x a = 0 → P x)
    (deduce : ∀ x, sc x a ≠ 0 → a x < 512 ∧ ((∀ y, a x < a y → P y) → P x)) (x : α) : P x := by
  by_cases e : sc x a = 0
  · exact given x e
  obtain ⟨lt,h⟩ := deduce x e
  apply h
  intro y hy
  exact restore154 sc a P given deduce y
termination_by 512 - a x
decreasing_by omega

theorem defining154 [DecidableEq α] {β : Type} (l : List α) (len : l.length = 256) (all : ∀ x, x ∈ l)
    (gs js : α → Scheme α)
    (ready : ∀ x, Matched (gs x) (js x) x)
    (sc : α → Rank α → Nat) (good : ∀ x, Improved (gs x) (js x) x (sc x))
    (one : ∀ x a, sc x a ≤ 1)
    (G : α → β) (legal : (α → β) → Prop)
    (deduce : ∀ K, legal K → ∀ a : Rank α, ∀ x, sc x a ≠ 0 →
      a x < 512 ∧ ((∀ y, a x < a y → K y = G y) → K x = G x)) :
    ∃ H : List α, H.length ≤ 154 ∧ ∀ K, legal K → (∀ x ∈ H, K x = G x) → K = G := by
  obtain ⟨a,ha⟩ := many154 len all gs js ready sc good
  refine ⟨l.filter (fun x => sc x a == 0),?_,?_⟩
  · have := tally l (fun x => sc x a) (fun x => one x a)
    omega
  · intro K hk agree
    funext x
    exact restore154 sc a (fun y => K y = G y)
      (fun y e => agree y (List.mem_filter.mpr ⟨all y,beq_iff_eq.mpr e⟩)) (deduce K hk a) x
#print axioms defining154
end Counting.Corr
