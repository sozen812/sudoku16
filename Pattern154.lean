import Volume154
namespace Counting.Corr
open Boost
variable {α : Type} [DecidableEq α]
structure Pattern (α : Type) where
  hi : List α
  lo : List α
  n : List (List α)
  r : List (List α)
  c : List (List α)

def Pattern.aux (p : Pattern α) (k : Nat) (t : Rank α) :=
  pin k false p.lo t && (!(allHit k p.n t) && (!(allHit k p.r t) && !(allHit k p.c t)))
def Pattern.ok (p : Pattern α) (k : Nat) (t : Rank α) :=
  pin k true p.hi t && p.aux k t
structure GoodList (u h l : List α) : Prop where
  sub : l ⊆ u
  nd : l.Nodup
  dis : ∀ x ∈ h, x ∉ l
structure Fan (u h : List α) (ls : List (List α)) : Prop extends GoodList u h ls.flatten where
  shape : ls.map List.length = [1,2,2,2]
structure Pattern.Valid (p : Pattern α) (u : List α) (e : Nat) : Prop where
  typ : e = 1 ∨ e = 2
  hs : p.hi ⊆ u
  hn : p.hi.Nodup
  hl : p.hi.length = 6+e
  low : GoodList u p.hi p.lo
  ll : p.lo.length = 1+e
  neg : GoodList u p.hi p.n.flatten
  small : ∀ l ∈ p.n, l.length ≤ 3
  nl : p.n.length = 14-2*e
  row : Fan u p.hi p.r
  col : Fan u p.hi p.c

theorem failedFan (m k : Nat) (pos : 0 < m) (hk : k ≤ m) {u h : List α} {ls : List (List α)}
    (a : Fan u h ls) :
    Decreasing m u (fun t => !(allHit k ls t)) (missed154 m k) 7 := by
  apply missBound m k _ _ pos hk _ _ a.sub a.nd
  have l : ls.flatten.length = 7 := by rw [List.length_flatten,a.shape]; rfl
  have v : volume m k ls = (m-k)*(m^2-k^2)^3 := by
    unfold volume
    rw [show (fun l : List α => m^l.length-k^l.length) =
        (fun d => m^d-k^d) ∘ List.length from rfl,← List.map_map,a.shape]
    simp [Nat.pow_succ,Nat.mul_assoc]
  rw [v,l]; exact Nat.le_refl _

theorem pinLow (m k : Nat) (hk : k ≤ m) {u h l : List α} (a : GoodList u h l) :
    Decreasing m u (pin k false l) (k^l.length) l.length := by
  constructor
  · intro r t e
    simp only [bit]
    cases z : pin k false l t
    · simp
    have q : pin k false l r = true := by
      simp only [pin,List.all_eq_true,beq_iff_eq,high,decide_eq_false_iff_not] at z ⊢
      exact fun x hx g => z x hx (Nat.le_trans g (e x))
    rw [q]; exact Nat.le_refl _
  · exact fromSmall a.sub (fun r => Nat.le_of_eq ((pinCount m k hk false l).size a.nd r).symm)

theorem Pattern.chance (m k : Nat) (pos : 0 < m) (hk : k ≤ m) {u : List α} {p : Pattern α}
    {e : Nat} (a : p.Valid u e) :
    Chance m u (p.ok k) (block154 m k e) (54+(if e = 1 then 5 else 1)) := by
  have n := missBound m k _ _ pos hk u p.n a.neg.sub a.neg.nd (smallVolume m k hk p.n a.small)
  rw [a.nl] at n
  have lo := pinLow m k hk a.low
  rw [a.ll] at lo
  have d := lo.mul pos (n.mul pos ((failedFan m k pos hk a.row).mul pos (failedFan m k pos hk a.col)))
  have fix : Fixed p.hi (bit (p.aux k)) := by
    intro x hx r i
    simp only [bit,aux,(pinCount m k hk false p.lo).stable x (a.low.dis x hx),
      (hitProduct m k hk p.n).stable x (a.neg.dis x hx),
      (hitProduct m k hk p.r).stable x (a.row.dis x hx),
      (hitProduct m k hk p.c).stable x (a.col.dis x hx)]
  have z := independentHigh a.hs ((pinCount m k hk true p.hi).size a.hn) fix d.prob
  rw [a.hl] at z
  rcases a.typ with rfl|rfl <;> exact z

def floor154 (m k e : Nat) := block154 m k e / m^(if e = 1 then 5 else 1)
theorem Pattern.floor (m k : Nat) (pos : 0 < m) (hk : k ≤ m) {u : List α} {p : Pattern α}
    {e : Nat} (a : p.Valid u e) (len : u.length = 54) (r : Rank α) :
    floor154 m k e ≤ mass m u (bit (p.ok k)) r := by
  have z := chance m k pos hk a r
  rw [len,Nat.pow_add,Nat.mul_comm (block154 m k e),Nat.mul_assoc] at z
  have t := Nat.le_of_mul_le_mul_left z (Nat.pow_pos pos)
  rw [Nat.mul_comm] at t
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans (Nat.div_mul_le_self _ _) t) (Nat.pow_pos pos)
end Counting.Corr
#print axioms Counting.Corr.Pattern.chance
