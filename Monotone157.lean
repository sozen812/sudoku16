import Union157
import Score163
namespace Counting.Corr
open Boost
variable {α : Type}
def Up (f : Rank α → Bool) := ∀ r t, (∀ i, r i ≤ t i) → f r → f t
theorem Up.inc {f : Rank α → Bool} (u : Up f) : Inc (bit f) := by
  intro r t e
  have q := u r t e
  unfold bit
  cases a : f r <;> cases b : f t <;> simp_all
theorem Up.and {f g : Rank α → Bool} (u : Up f) (v : Up g) : Up (fun r => f r && g r) := by
  intro r t e h
  simp only [Bool.and_eq_true] at *
  exact ⟨u r t e h.1,v r t e h.2⟩
theorem testUp (l : List (Group α)) (k : Nat) (m : Mode) : Up (test l m k) := by
  intro r t e h
  apply List.all_eq_true.mpr
  intro g mg
  have a := List.all_eq_true.mp h g mg
  have b (x : α) : k ≤ r x → k ≤ t x := fun q => Nat.le_trans q (e x)
  cases m <;> cases q : g.box <;>
    simp only [Group.ok,pass,q,Option.any,high,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a ⊢ <;>
    grind
theorem chunkUp (p : Chunk α) (k : Nat) : Up (p.ok .hidden k) := by
  intro r t e h
  have eq (v : Rank α) : p.ok .hidden k v =
      (high k v p.first.mate || (high k v p.first.row && test p.rest .hidden k v)) := by
    simp only [Chunk.ok,tailTest,Group.ok,pass]
    cases high k v p.first.mate <;> simp
  rw [eq] at h ⊢
  simp only [Bool.or_eq_true,Bool.and_eq_true,high,decide_eq_true_eq] at h ⊢
  exact h.imp (fun a => Nat.le_trans a (e _))
    (fun a => ⟨Nat.le_trans a.1 (e _),testUp _ _ _ r t e a.2⟩)
theorem hiddenUp (s : Scheme α) (k : Nat) : Up (s.ok .hidden k) :=
  (testUp s.base k .hidden).and ((chunkUp s.x k).and ((chunkUp s.y k).and (chunkUp s.z k)))

theorem flatCells (s : Scheme α) : (flat s).flatMap Group.cells = s.cells := by
  simp only [flat,List.flatMap_append]; rfl
theorem flatNaked (s : Scheme α) (k : Nat) : s.ok .naked k = test (flat s) .naked k := by
  funext r
  simp [Scheme.ok,Chunk.ok,Chunk.items,flat,test,tailTest,Bool.and_assoc]

variable [DecidableEq α]
theorem massPerm (m : Nat) {l k : List α} (p : l.Perm k) (f : Rank α → Nat) :
    mass m l f = mass m k f := by
  induction p with
  | nil => rfl
  | cons x _ ih => exact congrArg (roll m x) ih
  | swap x y l => exact rolls m _ _ _
  | trans _ _ ih jh => exact ih.trans jh
end Counting.Corr
