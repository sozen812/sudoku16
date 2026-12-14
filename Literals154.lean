import Chance154
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def pin (k : Nat) (b : Bool) (l : List α) (t : Rank α) := l.all fun x => high k t x == b
def hit (k : Nat) (l : List α) (t : Rank α) := l.any (high k t)
def allHit (k : Nat) (ls : List (List α)) (t : Rank α) := ls.all (fun l => hit k l t)
theorem pinCount (m k : Nat) (hk : k ≤ m) (b : Bool) (l : List α) :
    Counted m l (pin k b l) ((if b then m-k else k)^l.length) := by
  induction l with
  | nil => constructor <;> simp [pin]
  | cons x l ih =>
    have a : Counted m [x] (fun t => high k t x == b) (if b then m-k else k) := by
      constructor
      · intro y hy r i
        simp at hy
        simp [high,put,Ne.symm hy]
      intro _ r
      simp only [step,zeroMass,high,same]
      rw [branchSum m k hk (fun v => (v == b).toNat)]
      cases b <;> simp [branch]
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact a.and ih

theorem hitCount (m k : Nat) (hk : k ≤ m) (l : List α) :
    Counted m l (hit k l) (m^l.length - k^l.length) := by
  have p := pinCount m k hk false l
  have e : hit k l = fun r => !(pin k false l r) := by
    funext r
    clear p
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [hit,pin,List.all_cons,List.any_cons] at *
      rw [ih]
      cases high k r x <;> simp
  rw [e]
  constructor
  · intro x hx t i; rw [p.stable x hx]
  intro nd r
  have q : mass m l (fun a => (!(pin k false l a)).toNat) r +
      mass m l (fun a => (pin k false l a).toNat) r = m^l.length := by
    rw [← massPlus, show (fun a => (!(pin k false l a)).toNat + (pin k false l a).toNat) =
      fun _ => 1 by funext t; cases pin k false l t <;> rfl,massConst,Nat.mul_one]
  rw [p.size nd] at q
  simp only [Bool.false_eq_true,↓reduceIte] at q
  omega

def volume (m k : Nat) (ls : List (List α)) :=
  (ls.map (fun l => m^l.length - k^l.length)).prod
theorem hitProduct (m k : Nat) (hk : k ≤ m) (ls : List (List α)) :
    Counted m ls.flatten (allHit k ls) (volume m k ls) := by
  induction ls with
  | nil => constructor <;> simp [allHit,volume]
  | cons l ls ih => exact (hitCount m k hk l).and ih
omit [DecidableEq α] in
theorem upHit (k : Nat) (ls : List (List α)) : Up (allHit k ls) := by
  intro r t e h
  simp only [allHit,List.all_eq_true,hit,List.any_eq_true,high,decide_eq_true_eq] at h ⊢
  intro l hl
  obtain ⟨x,hx,he⟩ := h l hl
  exact ⟨x,hx,Nat.le_trans he (e x)⟩
end Counting.Corr
