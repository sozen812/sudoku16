import Pay155
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α] {s t : Scheme α} {x : α}
theorem step155 (h : Matched s t x) (m k : Nat) (pos : 0 < m) (hk : k ≤ m)
    {a1 a2 a3 b1 b2 b3 : Kind} (fs : s.Fits a1 a2 a3) (ft : t.Fits b1 b2 b3) (r : Rank α) :
    gain155 m k a1 a2 a3 + gain155 m k b1 b2 b3 ≤
      2*(mass m s.cells (triple s t k) r * D m + loss155 m k) := by
  have n : 0 < norm (wa m k) (wb m) := by
    have p : 0 < 2*m*m := Nat.mul_pos (Nat.mul_pos (by decide) pos) pos
    have q := Nat.mul_pos (Nat.add_pos_left p (3*k*k)) p
    exact Nat.mul_pos (Nat.pow_pos q) (Nat.pow_pos q)
  apply pay155 _ _ _ _ _ _ _ _ _ _ n _ (matchedCross h m k _ _ pos hk fs ft r)
  have a := h.fst
  have count : mass m s.cells (bit (s.ok .naked k)) r = wins m k .naked := by
    have nd := (List.nodup_cons.mp a.ready.1).2
    rw [← flatCells] at nd
    rw [flatNaked,← flatCells]
    unfold bit
    rw [groupProduct m k hk _ _ nd,a.sh,a.lg]
    rfl
  rw [← count,← orCount m k hk fs (List.nodup_cons.mp a.ready.1).2 r,
    ← orCount m k hk ft (List.nodup_cons.mp h.snd.ready.1).2 r,massPerm m h.perm,
    ← massPlus,← massPlus,← massPlus]
  congr 2
  funext u
  unfold either triple extra H bit join
  rw [h.sameA]
  cases t.ok .naked k u <;> cases s.ok .hidden k u <;> cases t.ok .hidden k u <;> rfl
end Counting.Corr
