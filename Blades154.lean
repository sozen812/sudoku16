import Neg154
namespace Sudoku173.Bonus
open Counting Counting.Boost Counting.Corr Sudoku173.Improve Sudoku173.Cross
def Away (x y : Cell) : Prop :=
  box y ≠ box x ∧ (y.1.1 = x.1.1 → y.1 = x.1) ∧ (y.2.1 = x.2.1 → y.2 = x.2)
theorem awaySwap (x y : Cell) : Away x.swap y.swap ↔ Away x y := by
  simp only [Away,box,Prod.swap]
  grind
def blades (p : Chunk Cell) : List (List Cell) :=
  [p.first.row] :: p.rest.map (fun g => [g.row,g.mate])
theorem bladeSub (p : Chunk Cell) : (blades p).flatten.Sublist p.cells := by
  have st (l : List (Group Cell)) :
      (l.map (fun g => [g.row,g.mate])).flatten.Sublist (l.flatMap Group.cells) := by
    induction l with
    | nil => exact .slnil
    | cons g l ih =>
      simp only [List.map_cons,List.flatten_cons,List.flatMap_cons]
      apply List.Sublist.append _ ih
      unfold Group.cells
      cases g.box
      · exact .cons_cons _ (.cons _ (.refl _))
      · exact .cons_cons _ (.cons _ (.cons _ (.refl _)))
  simp only [blades,List.flatten_cons,Chunk.cells,Chunk.items,List.flatMap_cons]
  apply List.Sublist.append _ (st p.rest)
  exact .cons_cons _ (List.nil_sublist _)
theorem bladeShape (p : Chunk Cell) (len : p.rest.length = 3) :
    (blades p).map List.length = [1,2,2,2] := by
  simp only [blades,List.map_cons,List.map_map]
  change 1 :: p.rest.map (fun _ => 2) = _
  rw [List.map_const',len]
  rfl
theorem bladeHit (p : Chunk Cell) (k : Nat) (r : Rank Cell) (e : p.ok .hidden k r)
    (low : high k r p.first.mate = false) : allHit k (blades p) r := by
  simp only [Chunk.ok,Group.ok,pass,low,tailTest,Bool.or_false,Bool.false_eq_true,
    ↓reduceIte,Bool.and_eq_true,test,List.all_eq_true] at e
  apply List.all_eq_true.mpr
  intro l m
  rcases List.mem_cons.mp m with a|a
  · subst l; simp [hit,e.1]
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp a
  simpa [hit] using e.2 g h
variable {G : Board} (h : Legal G)
theorem awayHigh {x y : Cell} (t : Tag) (a : Away x y) : y ∉ upper h x t := by
  intro m
  rcases List.mem_append.mp m with z|z
  · obtain ⟨l,q,rfl⟩ := List.mem_map.mp z
    have e := otherKey (hotKey q)
    rcases l with ⟨_|_,i⟩
    · have p := (colMark h x i).1
      exact e (congrArg Prod.snd (p.symm.trans (a.2.2 (by rw [p]))))
    · have p := (rowMark h x i).1
      exact e (congrArg Prod.snd (p.symm.trans (a.2.1 (by rw [p]))))
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp z
  exact a.1 rfl
theorem chunkAway (x : Cell) (w : I) (ne : w ≠ x.2.1) :
    ∀ y ∈ (blades (chunk h x w)).flatten, Away x y := by
  have row (i : I) : Away x (atCol h x (w,i)).row := by
    change Away x (R h x (point h x (w,i)))
    rw [rowPoint]
    exact ⟨fun e => ne (congrArg Prod.snd e),fun _ => rfl,fun e => False.elim (ne e)⟩
  intro y hy
  obtain ⟨l,m,n⟩ := List.mem_flatten.mp hy
  rcases List.mem_cons.mp m with z|z
  · subst l; rw [List.mem_singleton.mp n]; exact row _
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp z
  obtain ⟨j,v,rfl⟩ := List.mem_map.mp u
  obtain ⟨i,e,rfl⟩ := List.mem_map.mp v
  rcases List.mem_cons.mp n with t|t
  · rw [t]; exact row _
  rw [List.mem_singleton.mp t]
  let z := Z h x (point h x (w,i))
  change Away x z
  have eq : z.2 = (w,i) := by rw [show z.2 = _ from (zs h x _).1,rowPoint]
  have d : z.2.1 ≠ x.2.1 := by rw [eq]; exact ne
  refine ⟨fun a => d (congrArg Prod.snd a),?_,fun a => False.elim (d a)⟩
  intro a
  have em : z = anchor h x w := h.blk.unique _ _
    ((show box z = (x.1.1,w) from Prod.ext a (congrArg Prod.fst eq)).trans
      (anchorSpec h x w).1.symm) ((zs h x _).2.trans (anchorSpec h x w).2.symm)
  exact False.elim (((mem3 _ _).mp e) (congrArg Prod.snd (eq.symm.trans (congrArg Prod.snd em))))
end Sudoku173.Bonus
