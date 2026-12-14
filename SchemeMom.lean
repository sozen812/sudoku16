import Moments
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
def unitSq (m k : Nat) := k*((m-k)*(m-k)) + (m-k)*(m*m)
def chunkSq (m k : Nat) := k*((m-k)*(m-k)*unitSq m k^3) + (m-k)*(m^3*(m^4*m^4))
def schemeSq (m k : Nat) := (unitSq m k)^3 * (chunkSq m k * (chunkSq m k * chunkSq m k))
def rows (gs : List (Group α)) := gs.map Group.row
def mates (gs : List (Group α)) := gs.map Group.mate
def H (s : Scheme α) (k : Nat) (t : Rank α) := (s.ok .hidden k t).toNat
def flat (s : Scheme α) := s.base ++ (s.x.items ++ (s.y.items ++ s.z.items))
theorem listMom (m k : Nat) (hk : k ≤ m) (gs : List (Group α)) :
    Mom m (rows gs) (mates gs) (fun t => (test gs .hidden k t).toNat) (unitSq m k ^ gs.length) := by
  induction gs with
  | nil => exact emptyMom m
  | cons g gs ih =>
    have h := (atom m k hk g.row).bypass k hk g.mate
    simp only [List.length_nil,List.length_cons,Nat.zero_add,Nat.pow_zero,Nat.pow_one,Nat.one_mul] at h
    have e : (fun t => (test (g::gs) .hidden k t).toNat) =
        fun t => bypass k g.mate (fun a => (high k a g.row).toNat) t * (test gs .hidden k t).toNat := by
      funext t
      simp only [test,List.all_cons,andMul,Group.ok,pass,bypass]
      cases high k t g.mate <;> simp
    rw [e,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact h.mul ih
theorem chunkMom (m k : Nat) (hk : k ≤ m) (p : Chunk α) (len : p.rest.length = 3) :
    Mom m (rows p.items) (mates p.items) (fun t => (p.ok .hidden k t).toNat) (chunkSq m k) := by
  have h := ((atom m k hk p.first.row).mul (listMom m k hk p.rest)).bypass k hk p.first.mate
  simp only [rows,mates,List.length_map,List.length_cons,len,
    List.cons_append,List.nil_append] at h
  have e : (fun t => (p.ok .hidden k t).toNat) =
      bypass k p.first.mate (fun t => (high k t p.first.row).toNat * (test p.rest .hidden k t).toNat) := by
    funext t
    simp only [Chunk.ok,Group.ok,pass,tailTest,bypass]
    cases high k t p.first.mate <;> simp [andMul]
  rw [e]
  exact h

theorem schemeMom (m k : Nat) (hk : k ≤ m) (s : Scheme α)
    (a : s.base.length = 3) (b : s.x.rest.length = 3)
    (c : s.y.rest.length = 3) (d : s.z.rest.length = 3) :
    Mom m (rows (flat s)) (mates (flat s)) (H s k) (schemeSq m k) := by
  have h := (listMom m k hk s.base).mul ((chunkMom m k hk s.x b).mul
    ((chunkMom m k hk s.y c).mul (chunkMom m k hk s.z d)))
  rw [a] at h
  simp only [flat,rows,mates,List.map_append]
  have e : H s k = fun t => (test s.base .hidden k t).toNat *
      ((s.x.ok .hidden k t).toNat * ((s.y.ok .hidden k t).toNat * (s.z.ok .hidden k t).toNat)) := by
    funext t; simp only [H,Scheme.ok,andMul]
  rw [e]
  exact h
end Counting.Corr
#print axioms Counting.Corr.schemeMom
