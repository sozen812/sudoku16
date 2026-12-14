import Blades154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
structure Wing (s : Scheme Cell) (x z : Cell) (ls : List (List Cell)) : Prop where
  sub : ls.flatten.Sublist s.cells
  shape : ls.map List.length = [1,2,2,2]
  away : ∀ y ∈ ls.flatten, Away x y
  hit : ∀ k r, s.ok .hidden k r → high k r z = false → allHit k ls r

def mirror (ls : List (List Cell)) := ls.map (List.map Prod.swap)
theorem mirrorFlat (ls : List (List Cell)) : (mirror ls).flatten = ls.flatten.map Prod.swap := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [mirror,List.map_cons,List.flatten_cons,List.map_append] at *
    rw [ih]
theorem mirrorHit (ls : List (List Cell)) (k : Nat) (r : Rank Cell) :
    allHit k (mirror ls) r = allHit k ls (sr r) := by
  simp only [mirror,allHit,List.all_map,Function.comp_def,hit,List.any_map]
  rfl
theorem wingSwap {s : Scheme Cell} {x z : Cell} {ls : List (List Cell)}
    (a : Wing s x z ls) : Wing (ss s) x.swap z.swap (mirror ls) := by
  constructor
  · rw [mirrorFlat,cellsS]; exact a.sub.map _
  · simpa [mirror,List.map_map,Function.comp_def] using a.shape
  · intro y hy
    rw [mirrorFlat] at hy
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp hy
    exact (awaySwap ..).mpr (a.away u m)
  · intro k r e low
    rw [ssOK] at e
    rw [mirrorHit]
    exact a.hit _ _ e low

variable {G : Board} (h : Legal G)
noncomputable def wing (x z : Cell) := blades (chunk h x z.2.1)
theorem byRow (x z : Cell) (a : z.1.1 = x.1.1) (v : G z = G x) (ne : z ≠ x) :
    Wing (plan h x) x z (wing h x z) := by
  have d : z.2.1 ≠ x.2.1 := fun e => ne (h.blk.unique _ _ (Prod.ext a e) v)
  have eq : z = anchor h x z.2.1 := h.blk.unique _ _
    ((show box z = (x.1.1,z.2.1) from Prod.ext a rfl).trans (anchorSpec h x z.2.1).1.symm)
    (v.trans (anchorSpec h x z.2.1).2.symm)
  have choices : ∀ i j : I, i ≠ j → i = w1 j ∨ i = w2 j ∨ i = w3 j := by decide
  have c := choices _ _ d
  constructor
  · apply (bladeSub _).trans
    unfold Scheme.cells plan
    rcases c with u|u|u <;> rw [u]
    · exact List.sublist_append_left .. |>.trans (List.sublist_append_right ..)
    · exact List.sublist_append_left .. |>.trans ((List.sublist_append_right ..).trans (List.sublist_append_right ..))
    · exact List.sublist_append_right .. |>.trans ((List.sublist_append_right ..).trans (List.sublist_append_right ..))
  · exact bladeShape _ (by simp [chunk,line,len3])
  · exact chunkAway h x _ d
  intro k r e low
  apply bladeHit
  · simp only [Scheme.ok,plan,Bool.and_eq_true] at e
    rcases c with u|u|u <;> rw [u]
    · exact e.2.1
    · exact e.2.2.1
    · exact e.2.2.2
  · rw [mateAnchor,← eq]; exact low

theorem byCol (x z : Cell) (a : z.2.1 = x.2.1) (v : G z = G x) (ne : z ≠ x) :
    Wing (dual h x) x z (mirror (wing (trLegal h) x.swap z.swap)) :=
  wingSwap (byRow (trLegal h) x.swap z.swap a v (fun e => ne (congrArg Prod.swap e)))

theorem wingGood {x z : Cell} {s : Scheme Cell} {ls : List (List Cell)}
    (p : s.cells.Perm (plan h x).cells) (w : Wing s x z ls) (t : Tag) :
    Fan (plan h x).cells (upper h x t) ls := by
  refine ⟨⟨fun {_} m => p.mem_iff.mp (w.sub.subset m),?_,?_⟩,w.shape⟩
  · exact w.sub.nodup (p.nodup_iff.mpr (List.nodup_cons.mp (ready h x).1).2)
  · intro y m q
    exact awayHigh h t (w.away _ q) m
end Sudoku173.Bonus
