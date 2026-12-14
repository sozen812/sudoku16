import Upper155
import Restore154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve
abbrev Tag := Fin 3 × Fin 3 × Fin 3
abbrev Label := Bool × I
def tags : List Tag := (List.finRange 3).flatMap fun a =>
  (List.finRange 3).flatMap fun b => (List.finRange 3).map fun c => (a,b,c)
def degree (t : Tag) : Nat := if t.1 = 0 then 1 else 2
def pick (b : I) (i : Fin 3) : I := b + i.castSucc + 1
def rowKey (b : I) (t : Tag) := pick b t.2.1
def colKey (d : I) (t : Tag) := pick d t.2.2
def keys (b d : I) : List Label :=
  (other3 b).map (Prod.mk true) ++ (other3 d).map (Prod.mk false)
def wanted (b d : I) (t : Tag) (l : Label) : Bool :=
  if l.1 then l.2 == rowKey b t || (t.1 == 1 && l.2 == rowKey b (t.1,t.2.1+1,t.2.2))
  else l.2 == colKey d t || (t.1 == 2 && l.2 == colKey d (t.1,t.2.1,t.2.2+1))
def cold (b d : I) (t : Tag) := (keys b d).filter (wanted b d t)
def hot (b d : I) (t : Tag) := (keys b d).filter fun l => !(wanted b d t l)
def interior (b d : I) := coords.filter fun p => p != (b,d)
def must (b d : I) (t : Tag) (p : Q) : Bool :=
  !(hot b d t).contains (true,p.1) && !(hot b d t).contains (false,p.2)
def core (b d : I) (t : Tag) := (interior b d).filter (must b d t)
def free (b d : I) (t : Tag) := (interior b d).filter fun p => !(must b d t p)

theorem bonusTags (m k : Nat) : bonus154 m k =
    S tags (fun t => floor154 m k (degree t)) := by
  rw [show bonus154 m k = 9*floor154 m k 1 + 18*floor154 m k 2 by simp [bonus154,floor154]]
  generalize floor154 m k = f
  change 9*f 1 + 18*f 2 = f 1 + (f 1 + (f 1 + (f 1 + (f 1 + (f 1 + (f 1 + (f 1 + (f 1 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (f 2 + (0)))))))))))))))))))))))))))
  omega
set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
theorem degreeOk (t : Tag) : degree t = 1 ∨ degree t = 2 := by unfold degree; split <;> simp
theorem keyLengths (b d : I) (t : Tag) :
    (hot b d t).length + (core b d t).length = 6 + degree t ∧
    (cold b d t).length = 1 + degree t ∧ (free b d t).length = 14 - 2*degree t := by
  rcases t with ⟨a,i,j⟩
  revert b d a i j
  decide +kernel
theorem keyNd (b d : I) : (keys b d).Nodup := by revert b d; decide +kernel
theorem selectKeys (b d : I) (t : Tag) :
    (true,rowKey b t) ∈ cold b d t ∧ (false,colKey d t) ∈ cold b d t := by
  rcases t with ⟨a,i,j⟩
  revert b d a i j
  decide +kernel
theorem tagsDis (b d : I) : tags.Pairwise (fun s t =>
    (hot b d s).any (fun l => (cold b d t).contains l) ||
    (hot b d t).any (fun l => (cold b d s).contains l)) := by
  revert b d
  decide +kernel
end Sudoku173.Bonus
