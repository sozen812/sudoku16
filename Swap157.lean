import Side157
namespace Sudoku173.Cross
open Counting Counting.Boost Counting.Corr Sudoku173.Improve
def trans (G : Board) : Board := fun x => G x.swap
theorem trLegal {G : Board} (h : Legal G) : Legal (trans G) := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro x v
    obtain ⟨y,e,a⟩ := h.col.find x.swap v
    exact ⟨y.swap,e,a⟩
  · intro x y e a
    exact congrArg Prod.swap (h.col.unique x.swap y.swap e a)
  · intro x v
    obtain ⟨y,e,a⟩ := h.row.find x.swap v
    exact ⟨y.swap,e,a⟩
  · intro x y e a
    exact congrArg Prod.swap (h.row.unique x.swap y.swap e a)
  · intro x v
    obtain ⟨y,e,a⟩ := h.blk.find x.swap v
    have eq := congrArg Prod.swap e
    exact ⟨y.swap,eq,a⟩
  · intro x y e a
    have eq := congrArg Prod.swap e
    exact congrArg Prod.swap (h.blk.unique x.swap y.swap eq a)

def sg (g : Group Cell) : Group Cell :=
  ⟨g.row.swap,g.col.swap,g.box.map Prod.swap,g.mate.swap⟩
def sc (p : Chunk Cell) : Chunk Cell := ⟨sg p.first,p.rest.map sg⟩
def ss (s : Scheme Cell) : Scheme Cell := ⟨s.base.map sg,sc s.x,sc s.y,sc s.z⟩
def sr (r : Rank Cell) : Rank Cell := fun x => r x.swap
theorem sgOK (g : Group Cell) (m : Mode) (k : Nat) (r : Rank Cell) :
    (sg g).ok m k r = g.ok m k (sr r) := by
  simp [sg,Group.ok,sr,high,Option.any]; cases g.box <;> rfl
theorem testMap (l : List (Group Cell)) (m : Mode) (k : Nat) (r : Rank Cell) :
    test (l.map sg) m k r = test l m k (sr r) := by simp [test,List.all_map,Function.comp_def,sgOK]
theorem scOK (p : Chunk Cell) (m : Mode) (k : Nat) (r : Rank Cell) :
    (sc p).ok m k r = p.ok m k (sr r) := by
  cases m <;> simp only [sc,Chunk.ok,sgOK,tailTest,testMap] <;> rfl
theorem ssOK (s : Scheme Cell) (m : Mode) (k : Nat) (r : Rank Cell) :
    (ss s).ok m k r = s.ok m k (sr r) := by simp only [ss,Scheme.ok,scOK,testMap]
theorem flatMapS (s : Scheme Cell) : flat (ss s) = (flat s).map sg := by
  simp [flat,ss,sc,Chunk.items]
theorem cellsS (s : Scheme Cell) : (ss s).cells = s.cells.map Prod.swap := by
  rw [← flatCells,← flatCells,flatMapS]
  generalize flat s = l
  induction l with
  | nil => rfl
  | cons g l ih =>
    have eq : (sg g).cells = g.cells.map Prod.swap := by
      simp [sg,Group.cells]; cases g.box <;> rfl
    simp only [List.map_cons,List.flatMap_cons,List.map_append,ih,eq]
theorem rowsS (s : Scheme Cell) : rows (flat (ss s)) = (rows (flat s)).map Prod.swap := by
  rw [flatMapS,rows,rows,List.map_map,List.map_map]; rfl
theorem matesS (s : Scheme Cell) : mates (flat (ss s)) = (mates (flat s)).map Prod.swap := by
  rw [flatMapS,mates,mates,List.map_map,List.map_map]; rfl
theorem nsS (l : List (Group Cell)) : ns (l.map sg) = ns l := by
  unfold ns
  rw [List.countP_map]
  apply congrArg (fun f => List.countP f l)
  funext x; simp [sg]
theorem nlS (l : List (Group Cell)) : nl (l.map sg) = nl l := by
  unfold nl
  rw [List.countP_map]
  apply congrArg (fun f => List.countP f l)
  funext x; simp [sg]
theorem fitS {p : Chunk Cell} {a : Kind} (e : p.fits a) : (sc p).fits a := by
  simp only [Chunk.fits,sc,nsS,nlS]
  simpa [sg,Chunk.fits] using e
theorem swapND {l : List Cell} (h : l.Nodup) : (l.map Prod.swap).Nodup :=
  List.Pairwise.map _ (fun _ _ n e => n (congrArg Prod.swap e)) h
theorem swappedSide {s : Scheme Cell} {x : Cell} (a : Side s x) : Side (ss s) x.swap := by
  obtain ⟨nd,len,i,j,k,fit⟩ := a.ready
  refine ⟨⟨?_,?_,i,j,k,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [cellsS]; exact swapND nd
  · rw [cellsS,List.length_map,len]
  · exact ⟨(nsS _).trans fit.sh,(nlS _).trans fit.lg,fitS fit.fx,fitS fit.fy,fitS fit.fz,fit.sum⟩
  · simp [ss,a.base]
  · simp [ss,sc,a.a]
  · simp [ss,sc,a.b]
  · simp [ss,sc,a.c]
  · rw [rowsS,matesS,← List.map_append]; exact swapND a.nd
  · rw [flatMapS,nsS,a.sh]
  · rw [flatMapS,nlS,a.lg]
end Sudoku173.Cross
